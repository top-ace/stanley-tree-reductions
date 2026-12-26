<div align="center">

# Four structural reductions for the chromatic symmetric function of a tree

**Shuhao Yan** · Nankai University, Tianjin, China  
December 26, 2026 · v1.0.0

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25647288-007EC6?style=flat-square&logo=zenodo&logoColor=white)](https://doi.org/10.5281/zenodo.25647288)
[![Preprint PDF · 23 pages](https://img.shields.io/badge/Preprint_PDF-23_pages-193F5C?style=flat-square&logo=adobeacrobatreader&logoColor=white)](main.pdf)
[![Version v1.0.0](https://img.shields.io/badge/Version-v1.0.0-155C62?style=flat-square&logo=github&logoColor=white)](https://github.com/top-ace/stanley-tree-reductions)
[![Lean 4.36 · 100% Verified (0 sorry, 135/135 leanchecker)](https://img.shields.io/badge/Lean_4.36-100%25_Verified_%280_sorry%2C_135%2F135_leanchecker%29-238636?style=flat-square)](lean/REPLAY.txt)
[![ORCID 0009-0002-6707-6889](https://img.shields.io/badge/ORCID-0009--0002--6707--6889-A6CE39?style=flat-square&logo=orcid&logoColor=white)](https://orcid.org/0009-0002-6707-6889)
[![Python · 8/8 Checks](https://img.shields.io/badge/Python-8%2F8_Checks-238636?style=flat-square&logo=python&logoColor=white)](code/README.md)
[![Manuscript · CC BY 4.0](https://img.shields.io/badge/Manuscript-CC_BY_4.0-4A6FA5?style=flat-square&logo=creativecommons&logoColor=white)](LICENSE)
[![Code · MIT License](https://img.shields.io/badge/Code-MIT-705884?style=flat-square)](lean/LICENSE)

[**Zenodo v1.0.0**](https://doi.org/10.5281/zenodo.25647288) · [**All versions**](https://doi.org/10.5281/zenodo.25647287) · [**Read the paper**](main.pdf) · [**Four theorems**](#four-theorems) · [**22 Lean entry points**](#22-lean-entry-points) · [**Reproduce**](#reproduce-the-results) · [**Cite**](#citation)

</div>

---

Which constructions can be recognized from a tree's chromatic symmetric function alone? **Equal subdivisions and uniform rooted products can both be recognized and reversed.** If a smallest pair of nonisomorphic trees with the same function exists, neither tree can arise from either nontrivial construction. Two further results identify what additional information suffices to reconstruct a tree after a local change or at a centroid.

The author worked with language models on the proofs, formalization and manuscript. **Lean 4.36.0 verifies all four main theorems and their finite graph interfaces.** The [kernel replay](lean/REPLAY.txt) covers all 135 library modules. The [axiom audit](lean/AXIOMS.tsv) records only `propext`, `Classical.choice` and `Quot.sound`. The [eight Python checks](code/README.md) test examples and finite ranges independently.

## Four theorems

For a finite tree $T$, delete an edge set $D$ and record the component orders. Writing $\mathcal{C}(T-D)$ for the resulting components, the unsigned cut polynomial is

$$
U_T=\sum_{D\subseteq E(T)}\prod_{C\in\mathcal{C}(T-D)}p_{|C|}.
$$

For trees this contains exactly the information in the chromatic symmetric function. A coefficient indexed by a partition $\lambda$ acquires the sign $(-1)^{n-\ell(\lambda)}$ in the power-sum expansion.

### 1. Equal subdivisions

Replace each edge of an $m$-vertex tree $R$ by a path of $b$ edges, with $b\ge 2$. For a tree $T$ of order $b(m-1)+1$, let $C_b$ count one-edge cuts having a side of order divisible by $b$. The following two tests are jointly necessary and sufficient.

$$
T\cong S_b(R)\ \text{for some }R
\quad\Longleftrightarrow\quad
C_b=2(m-1)\quad\text{and}\quad [p_1p_b^{m-1}]U_T=m.
$$

For any part $j$ of $\lambda\vdash m$, replace one copy of $j$ by $b(j-1)+1$ and multiply the other parts by $b$ to obtain $\mu$. Then $[p_\lambda]U_R=[p_\mu]U_T/m_j(\lambda)$, where $m_j$ is the multiplicity of $j$. The inverse includes $j=1$. Descent is strict for $m\ge 2$. [Proof in Section 3](sections/03-subdivision.tex)

### 2. Uniform rooted products and two tails

Fix a rooted tree $B$ of order $b\ge 2$. In its open polynomial $E_B(y)$ the root component of order $i$ contributes $y^i$. Let $q_j$ be obtained from $E_B(y)^j$ by replacing each $y^i$ linearly by $p_i$. For a tree $T$ of order $Nb$ with $N\ge 2$,

$$
U_T\in\mathbb{Q}[q_1,q_2,\ldots]
\quad\Longleftrightarrow\quad T\cong H\circ B
\ \text{for some tree }H\text{ of order }N.
$$

At a prescribed block order, a truncated $N$th root recovers the only candidate. The rooted factors and the full substitution must both pass validation. Projection then recovers $U_H$ and strictly reduces a counterexample pair. For equal-order tails on a fixed core, the two orientations together give rigidity. One orientation suffices when an automorphism exchanges the ports. [Recognition](sections/04-tiling.tex) · [Two tails](sections/07-tails.tex) · [Recovery](sections/08-candidate.tex)

### 3. One leaf or one replacement

Let $A_T(z)$ sum $z^{|S|}(2/3)^{|\partial_T S|}$ over nonempty connected vertex sets $S$, where the boundary counts edges leaving $S$. **The difference $A_T-A_{T-v}$ determines the tree with its leaf $v$ marked.** Consequently, for equal-$U$ trees of order at least two, a single pair of matching leaf-deletion values is equivalent to isomorphism. The difference also recovers the rooted remainder when two distinct known bags of branches are exchanged at the same host. [Proof in Section 9](sections/09-cards.tex)

### 4. Two largest branches and three attachment vertices

Suppose two trees have the same $U$ and exactly two centroid branches attain the maximum order $a<n/2$. Remove the centroid and its neighbor in each of those branches. Pool the remaining rooted branches with multiplicity. Let $g$ be the total order of their multiset intersection and $h$ the absolute difference in the two pool cardinalities.

| Available information | Sufficient for isomorphism |
| :--- | :---: |
| No cardinality condition | $g\ge a-4$ |
| Equal cardinalities | $g\ge a-5$ |
| Cardinality difference $h>0$ | $g+h\ge a-3$ |

With the complete pool, the two univariate polynomials $G(X,3)$ and $C_T(X,3)$ determine the three bags up to exchanging the ends. The two end bags have equal mass within each realization. The central bag is recovered simultaneously.

> [!NOTE]
> The exact thresholds in Sections 10.5–10.6 concern **restricted shifted observations**. The witness trees have different full cut polynomials. The common-mass conditions above are sufficient for equal-$U$ trees. The general tree distinction problem is not resolved here.

[Joint allocation](sections/10-allocation.tex) · [Residual orders](sections/10b-residual.tex) · [Sharpness at each cardinality difference](sections/10c-switch.tex)

## 22 Lean entry points

The table follows [Appendix A.1](sections/11-verification.tex). Import `StanleyRed` and prefix each name below with `StanleyRed.`. The graph interface uses `SimpleGraph.IsTree` and the [cut sum over actual edge subsets](lean/StanleyRed/CutSum.lean). Each link points to the declaration in the release source.

| No. | Result | Lean declaration |
| ---: | :--- | :--- |
| 1 | T1 · Recognition by paths | [`Subdivision.recognition_by_paths`](lean/StanleyRed/Subdivision/Paths.lean#L60) |
| 2 | T1 · Marked coefficient inverse | [`Subdivision.Routes.inverse`](lean/StanleyRed/Subdivision/Paths.lean#L72) |
| 3 | T1 · Strict counterexample descent | [`Subdivision.Routes.strict_descent`](lean/StanleyRed/Subdivision/Paths.lean#L82) |
| 4 | T2 · Membership and fixed block | [`ProductGraph.self_certify`](lean/StanleyRed/Decoration/Graph.lean#L46) |
| 5 | T2 · Test without a supplied block | [`ProductGraph.test_iff`](lean/StanleyRed/Decoration/Graph.lean#L84) |
| 6 | T2 · Uniqueness of the rooted block | [`ProductGraph.unique_root`](lean/StanleyRed/Decoration/Graph.lean#L70) |
| 7 | T2 · Strict quotient descent | [`ProductGraph.strict_descent`](lean/StanleyRed/Decoration/Descent.lean#L31) |
| 8 | T2 · Two orientations on any core | [`Mirror.Graph.two_orientations`](lean/StanleyRed/Mirror/Graph.lean#L51) |
| 9 | T2 · Interchangeable ports | [`Mirror.Graph.rigid`](lean/StanleyRed/Mirror/Graph.lean#L68) |
| 10 | T3 · Existence of a matched leaf pair | [`Cards.Subsets.leaf_iff`](lean/StanleyRed/Cards/Connected.lean#L116) |
| 11 | T3 · Same-host replacement | [`Cards.Subsets.exchange_iff`](lean/StanleyRed/Cards/Connected.lean#L128) |
| 12 | T3 · One leaf difference | [`Cards.Subsets.leaf_change_iff`](lean/StanleyRed/Cards/Change.lean#L62) |
| 13 | T3 · One replacement difference | [`Cards.Subsets.exchange_change_iff`](lean/StanleyRed/Cards/Change.lean#L39) |
| 14 | T4 · Recognition of the two-branch domain | [`Cards.Detect.certified_iff`](lean/StanleyRed/Cards/Detect.lean#L167) |
| 15 | T4 · Shifted endpoint | [`Cards.Frame.Twin.endpoint`](lean/StanleyRed/Cards/Endpoint.lean#L69) |
| 16 | T4 · Common mass | [`Cards.two_largest_four`](lean/StanleyRed/Cards/Endpoint.lean#L141) |
| 17 | T4 · Joint allocation | [`Cards.three_hosts`](lean/StanleyRed/Cards/Hosts.lean#L72) |
| 18 | T4 · Two univariate inputs | [`Cards.three_hosts_two_inputs`](lean/StanleyRed/Cards/Reduced.lean#L33) |
| 19 | T4 · Cardinality refinement | [`Cards.two_largest_count`](lean/StanleyRed/Residual/Graph.lean#L71) |
| 20 | T4 · Residual orders | [`Cards.two_largest_residues`](lean/StanleyRed/Residual/Graph.lean#L87) |
| 21 | T4 · Exact threshold at fixed weight | [`Sharpness.graph_threshold`](lean/StanleyRed/Sharpness/Graph.lean#L45) |
| 22 | T4 · Exact threshold at each count gap | [`Sharpness.Switch.graph_threshold`](lean/StanleyRed/Sharpness/CountThreshold.lean#L72) |

## Reproduce the results

From the repository root, with the prerequisites below installed and the pinned caches populated, run the three checks together in a POSIX shell.

```sh
set -eu
export LEAN_NUM_THREADS=4 SOURCE_DATE_EPOCH=1798243200
python3 -B code/verify_all.py
(cd lean && python3 -B -u scripts/verify.py)
tectonic --only-cached --untrusted --keep-logs --color never main.tex
```

| Component | Tested environment | First setup |
| :--- | :--- | :--- |
| [Python suite](code/README.md) | Python 3.12.3 and NetworkX 3.7 | Run `python3 -m pip install -r code/requirements.txt` in a virtual environment. |
| [Lean project](lean/README.md) | Linux, Lean 4.36.0, [locked dependencies](lean/lake-manifest.json) | With Elan and Git installed, run `(cd lean && LEAN_NUM_THREADS=4 lake exe cache get)` if the dependency cache is absent. |
| [Manuscript](main.tex) | Tectonic 0.17.0 | Populate the TeX bundle once with `tectonic --untrusted main.tex` if no cached bundle is available. |

The release build used cached resources only. The [Lean driver](lean/scripts/verify.py) checks library source hashes, builds with warnings as errors, audits every declaration and replays each module in a separate kernel process. Fresh reports go to `lean/.scratch/verification/`. Compare the [module inventory](lean/INVENTORY.json), [build](lean/BUILD.txt), [axiom list](lean/AXIOMS.tsv) and [replay](lean/REPLAY.txt).

### Release files

| File | Contents |
| :--- | :--- |
| `main.pdf` | The 23-page preprint, including the formal statement index |
| `paper-reductions-source.zip` | All public sources, documentation, licenses and verification records |
| `paper-reductions-latex.zip` | The 16 TeX files needed to build the paper, including the bibliography and figures |
| `StanleyRed-lean.zip` | Standalone Lean project with the pinned manifest and kernel records |
| `tree-checks.zip` | Standalone Python suite, dependency pin and eight expected outputs |

The source archives open at their respective project roots. Extract them into separate directories. The PDF is a separate release file. Build it from `main.tex` in a source-only checkout. With all five assets and `SHA256SUMS.txt` in one directory, run `sha256sum -c SHA256SUMS.txt`.

## Citation

```bibtex
@misc{yan2026tree_reductions,
  author    = {Shuhao Yan},
  title     = {Four structural reductions for the chromatic symmetric function of a tree},
  year      = {2026},
  month     = dec,
  version   = {1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25647288},
  url       = {https://doi.org/10.5281/zenodo.25647288}
}
```

- **Version 1.0.0 DOI:** [10.5281/zenodo.25647288](https://doi.org/10.5281/zenodo.25647288)
- **All-versions Concept DOI:** [10.5281/zenodo.25647287](https://doi.org/10.5281/zenodo.25647287)

**Companion preprints.**
- Shuhao Yan, *Reconstructing trees with at least three edges of maximum split size*, v3.0.0 (100% Lean 4.36 verified). [Zenodo DOI 10.5281/zenodo.25651282](https://doi.org/10.5281/zenodo.25651282) · [All versions 10.5281/zenodo.25514130](https://doi.org/10.5281/zenodo.25514130) · [GitHub](https://github.com/top-ace/stanley-tree-m3)
- Shuhao Yan, *Trees of diameter seven are determined by their chromatic symmetric functions*, v2.0.0 (100% Lean 4.36 verified). [Zenodo DOI 10.5281/zenodo.25654164](https://doi.org/10.5281/zenodo.25654164) · [All versions 10.5281/zenodo.25647818](https://doi.org/10.5281/zenodo.25647818) · [GitHub](https://github.com/top-ace/stanley-tree-diameter7)

## License and contact

The paper, LaTeX sources and this README are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [Lean proofs](lean/LICENSE) and [Python checks](code/LICENSE) use the MIT License. See the [license terms](LICENSE).

**Shuhao Yan** · Nankai University, Tianjin, China · [ORCID 0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889)  
[topaace@gmail.com](mailto:topaace@gmail.com) · [2612088@mail.nankai.edu.cn](mailto:2612088@mail.nankai.edu.cn)
