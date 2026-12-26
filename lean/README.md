# StanleyRed · v1.0.0

**Shuhao Yan** · Nankai University, Tianjin, China  
[ORCID 0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889) · December 26, 2026

Lean 4.36.0 verifies all four main theorems and their finite simple graph
interfaces. The kernel replay covered **135/135 modules with 0 sorry**.
The graph definitions start in [CutSum.lean](StanleyRed/CutSum.lean).
Use `import StanleyRed` to load the library. The results use `SimpleGraph.IsTree` and
`StanleyRed.Cuts.cutU`. Different graphs may have different vertex types.

## Verification records

- [REPLAY.txt](REPLAY.txt) lists 135 successful kernel invocations.
- [AXIOMS.tsv](AXIOMS.tsv) records 3,077 module-level declarations.
  Ten identical generated theorems occur twice. There are 3,067 distinct
  names, including 2,399 theorem names. The audit also examines 4,969
  direct references in types and bodies.
- [INVENTORY.json](INVENTORY.json) lists every module, source digest and
  the digests of its three compiled objects.
- [BUILD.txt](BUILD.txt) records the compiler version and build checks.

## Reproduce the kernel checks

Use Linux, Python 3.10 or newer and the Lean distribution specified in
`lean-toolchain` (4.36.0). The supplied manifest pins Mathlib to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Provide the corresponding
prebuilt Lake dependency cache at `.lake/packages`. The source archive
excludes the cache and the project's compiled objects. For a first setup
with Elan, Git and network access, run `LEAN_NUM_THREADS=4 lake exe cache get`
in this directory. Skip that command when the pinned dependencies and their
compiled objects are already present. Run the following in the directory
containing `lean-toolchain`.

```sh
export LEAN_NUM_THREADS=4
python3 -B -u scripts/verify.py
```

The first command issued to Lake uses `--no-build` for all directly
imported Mathlib modules and their dependencies. Missing cache entries
must be supplied before compilation. The script builds the library
with warnings treated as failures, checks the dependency closure again,
then checks that the sets of source modules, compiled modules and
imported modules agree. It rejects placeholder proofs, custom axioms
and native decision shortcuts. `scripts/Axioms.lean` enumerates every
project declaration in the imported environment, including generated
and private declarations. It checks every direct dependency of the stored
types and values as well. If two modules generate a theorem under the same
name, both its type and its proof must agree. The audit reports distinct
names separately from the sum of module counts. The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`.

The final step runs `leanchecker -v` in a fresh single-threaded process
for each library module, including import-only modules. An argument to
this checker can denote a module prefix. For modules with descendants,
the driver provides a search path with exactly the target's three
byte-for-byte verified object files and links to the normal import
artifacts. Each invocation must report exactly the requested module
and exit successfully. Dependencies are the pinned Lean and Mathlib
environment. The scope of replay is the complete `StanleyRed` library.
No modified checker or extra kernel option is used.

The driver first compares the 135 library sources with the release
inventory. Fresh reports go into `.scratch/verification/`. The driver
compares declaration and axiom records, module names and replay counts
against the distributed evidence. The distributed files remain unchanged.
Elapsed times and compiled object hashes may depend on the host.

## Main entry points

All names in the following table omit the prefix `StanleyRed.`.

| Result | Declarations |
| --- | --- |
| Equal subdivisions | `Subdivision.recognition_by_paths`, `Subdivision.Routes.inverse`, `Subdivision.Routes.iso_iff`, `Subdivision.Routes.strict_descent` |
| Fixed and unknown rooted products | `ProductGraph.self_certify`, `ProductGraph.test_iff`, `ProductGraph.unique_root`, `ProductGraph.strict_descent` |
| Two tails | `Mirror.Graph.two_orientations`, `Mirror.Graph.rigid`, `Mirror.Graph.direct_edge` |
| A specified leaf and a common replacement | `Cards.Subsets.leaf_iff`, `Cards.Subsets.exchange_iff` |
| One change without assuming equal cut sums | `Cards.Subsets.leaf_change_iff`, `Cards.Subsets.one_change_iff`, `Cards.Subsets.exchange_change_iff` |
| Three bags and two largest branches | `Cards.three_hosts`, `Cards.Detect.certified_iff`, `Cards.two_largest`, `Cards.two_largest_four` |
| Arbitrary boundary weight and two univariate inputs | `Cards.Subsets.connectedC_eq`, `Cards.three_hosts_two_inputs`, `Cards.two_largest_reduced` |
| Additional conditions on the pool | `Cards.two_largest_equal_count`, `Cards.two_largest_count`, `Cards.two_largest_residues` |
| Fixed-weight observations | `Sharpness.graph_threshold`, `Sharpness.graph_witness` |
| Symbolic observations at each count difference | `Sharpness.Switch.graph_threshold`, `Sharpness.Switch.graph_witness`, `Sharpness.Switch.graph_reconstruct` |

Both witness families have different full cut polynomials. The sharpness claims
are specific to the indicated shifted observations. The manuscript defines the
additional data in the reconstruction results explicitly.

## Citation and license

See the [repository](https://github.com/top-ace/stanley-tree-reductions)
for the article and its 22-entry guide to the formalization.
The software is available under the [MIT License](LICENSE).
