#!/usr/bin/env python3
"""Build the Lean library, compare its source/import inventories, audit
axioms and replay each module in its own stock Lean 4.36 checker process.
Run from this package after its locked dependencies have been cached."""
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
PACKAGE = "StanleyRed"
LIB = ROOT / ".lake/build/lib/lean"
REP = ROOT / ".scratch" / "verification"
REP.mkdir(exist_ok=True, parents=True)
VIEW = ROOT / ".scratch/one-module"
VIEW.mkdir(exist_ok=True, parents=True)
env = dict(os.environ, LEAN_NUM_THREADS="4")
def run(command, envp=env):
    p = subprocess.run(command, text=True, encoding="utf-8", stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, env=envp)
    if p.returncode:
        print(p.stdout[-4000:],file=sys.stderr)
        raise RuntimeError((command,p.returncode))
    return p.stdout

def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def module_name(path):
    return ".".join(path.with_suffix("").parts)

def sources():
    return {module_name(p):p for p in sorted([Path(PACKAGE+".lean"),
                 *Path(PACKAGE).rglob("*.lean")])}

def module_paths(m):
    f = LIB / (m.replace(".","/")+".olean")
    return [f,Path(str(f)+".server"),Path(str(f)+".private")]

def single_view(m, leanpath):
    """The stock checker interprets a name as a *prefix*. A module
    with descendants needs an exact-name view. Copy the three unmodified target artifacts. All imported files
    resolve via links to the original Lake objects. Lean's real-path search
    lists just the copied target under this view. Check the resulting name
    and the hashes of all three files, including the private constants."""
    if not (LIB/m.replace(".","/")).is_dir():
        return leanpath
    dst = VIEW/m
    dst.mkdir(exist_ok=True)
    current = LIB
    for depth, name in enumerate(m.split(".")):
        parent = dst / current.relative_to(LIB)
        parent.mkdir(exist_ok=True)
        for src in current.iterdir():
            if src == current / name and depth+1 < len(m.split(".")):
                continue
            if src in module_paths(m):
                continue
            if current == LIB and not src.name.startswith(PACKAGE):
                continue
            if not src.is_dir() and not src.name.endswith((".olean",".olean.server",".olean.private",".ir")):
                continue
            path = parent / src.name
            if not path.exists() and not path.is_symlink():
                path.symlink_to(src)
            if not path.is_symlink() or path.resolve()!=src.resolve():
                raise RuntimeError(f"view link mismatch: {path}")
        current /= name
    for src in module_paths(m):
        copy = dst / src.relative_to(LIB)
        if copy.is_symlink():
            raise RuntimeError(f"unexpected target link: {copy}")
        shutil.copyfile(src,copy)
        if digest(copy)!=digest(src):
            raise RuntimeError(f"view copy mismatch: {copy}")
    paths = leanpath.split(os.pathsep)
    if str(LIB) not in paths:
        raise RuntimeError("missing project library in Lake's LEAN_PATH")
    return os.pathsep.join(str(dst) if z==str(LIB) else z for z in paths)

def replay(m, leanpath):
    local = dict(env, LEAN_NUM_THREADS="1", LEAN_PATH=single_view(m,leanpath))
    out = run(["leanchecker","-v",m],local)
    if out.strip() != "replaying "+m:
        raise RuntimeError(f"expected exactly one replay of {m}, got {out!r}")
    return out.strip()

def main():
    start = now()
    version = run(["lean","--version"]).strip()
    if "version 4.36.0," not in version or Path("lean-toolchain").read_text().strip()!="leanprover/lean4:v4.36.0":
        raise RuntimeError(version)
    src = sources()
    source_hashes = {m:digest(path) for m,path in src.items()}
    inventory = json.loads((ROOT / "INVENTORY.json").read_text(encoding="utf-8"))
    expected = {m: row["sha256"] for m, row in inventory["modules"].items()}
    if source_hashes != expected or len(src) != 135:
        raise RuntimeError("library sources do not match the v1.0.0 inventory")
    math = set()
    for m,path in src.items():
        code = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|extern|implemented_by)\b",code):
            raise RuntimeError(f"unexpected primitive in {m}")
        for dep in re.findall(r"^(?:public )?import (\S+)", code, re.M):
            if dep.startswith("Mathlib."):
                math.add(dep)
            elif dep not in src:
                raise RuntimeError(f"unexpected dependency {dep} in {m}")
    cmds = [["lake","--no-build","build",*sorted(math)],["lake","--wfail","build"],
            ["lake","--no-build","build"]]
    with (REP/"BUILD.txt").open("w") as out:
        print(start,version,"LEAN_NUM_THREADS=4",sep="\n",file=out)
        for cmd in cmds:
            print("$"," ".join(cmd),file=out,flush=True)
            log=run(cmd)
            print(log,end="",file=out,flush=True)
            if re.search(r"\bBuilt (?:Mathlib|Batteries|Aesop|Qq)\b|warning:|error:",log):
                raise RuntimeError("unexpected build action")
    active = {module_name(p.relative_to(LIB)) for p in (LIB/PACKAGE).rglob("*.olean")}
    active.add(PACKAGE)
    if active!=set(src):
        raise RuntimeError(f"source/object mismatch: {active^set(src)}")
    path = run(["lake","env","printenv","LEAN_PATH"]).strip()
    checked = run(["lean","scripts/Axioms.lean"],dict(env,LEAN_PATH=path,LEAN_NUM_THREADS="1"))
    ax = {}
    for line in checked.splitlines():
        if line.startswith("MODULE\t"):
            _,m,n=line.split("\t")
            ax[m]=int(n)
    if set(ax)!=set(src) or not checked.strip().splitlines()[-1].startswith("PASS "):
        raise RuntimeError(f"source/import mismatch: {set(src)^set(ax)}")
    (REP/"AXIOMS.tsv").write_text(checked)
    reference = (ROOT / "AXIOMS.tsv").read_text(encoding="utf-8")
    if Counter(checked.splitlines()) != Counter(reference.splitlines()):
        raise RuntimeError("audit differs from the recorded declaration and axiom sets")
    print(checked.strip().splitlines()[-1],flush=True)
    seen=Counter()
    artifacts={m:[digest(p) for p in module_paths(m)] for m in src}
    with (REP/"REPLAY.txt").open("w") as log:
        print(start,version,"LEAN_NUM_THREADS=1 leanchecker -v <module> (one process per module)",
              sep="\n",file=log)
        for i,m in enumerate(ax,1):
            before=time.monotonic()
            raw=replay(m,path)
            seen[m]+=1
            print(f"OK {m} exit=0 declarations={ax[m]} seconds={time.monotonic()-before:.2f} | {raw}",
                  file=log,flush=True)
            if i%10==0 or i==len(src):
                print(f"{i}/{len(src)} {m}",flush=True)
        if seen!=Counter(src.keys()):
            raise RuntimeError(seen)
        if source_hashes!={m:digest(p) for m,p in sources().items()} or artifacts!={m:[digest(p) for p in module_paths(m)] for m in src}:
            raise RuntimeError("sources or objects changed during replay")
        print(f"PASS {len(seen)}/{len(src)} modules, {sum(ax.values())} declarations, {now()}",file=log)
    (REP/"INVENTORY.json").write_text(json.dumps({
        "start_utc":start,"finish_utc":now(),"version":version,
        "checker":"leanchecker -v (one module per process)",
        "module_count":len(seen),"declaration_count":sum(ax.values()),
        "modules":{m:{"source":str(src[m]),"sha256":source_hashes[m],
            "olean_server_private_sha256":artifacts[m],"declarations":ax[m]} for m in src}
        },indent=2)+"\n")
    def replayed(path):
        return Counter(re.findall(r"^OK (\S+) exit=0 declarations=(\d+) ", path.read_text(), re.M))
    if replayed(REP/"REPLAY.txt") != replayed(ROOT/"REPLAY.txt"):
        raise RuntimeError("replayed modules or declaration counts differ from release")
    print("PASS",now(),flush=True)

if __name__=="__main__":
    main()
