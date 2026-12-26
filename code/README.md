# Finite tree checks · v1.0.0

**Shuhao Yan** · Nankai University, Tianjin, China  
[ORCID 0009-0002-6707-6889](https://orcid.org/0009-0002-6707-6889) · December 26, 2026

All **8/8 checks** passed. These tests use exact integer or rational arithmetic
on finite trees. They are independent checks of the statements and examples
in [Four structural reductions for the chromatic symmetric function of a tree](https://github.com/top-ace/stanley-tree-reductions).
The general proofs in Lean do not use the enumeration results.

## Run all eight checks

Use Python 3.12 with [NetworkX 3.7](requirements.txt). The recorded transcripts
were generated with Python 3.12.3 on Linux. In this directory, run the following
commands in an environment with Python and pip.

```sh
python3 -m pip install -r requirements.txt
python3 -B verify_all.py
```

Skip the first command when NetworkX 3.7 is installed. The tests run offline.
Keep assertions enabled. The [runner](verify_all.py) starts a fresh interpreter
for each script, propagates any failure and compares standard output with
the adjacent text record. It permits variation in the Python 3.12 patch
number. A successful run ends with `PASS 8 independent test runs`.

## What each check measures

| Script | Coverage | Expected output |
| :--- | :--- | :--- |
| [verify_T1.py](verify_T1.py) | Subdivision recognition on 2,287 free trees of orders 2–13. The inverse formula is tested for 17,343 marked parts, including 5,606 singletons. | [T1](verify_T1.txt) |
| [verify_T2.py](verify_T2.py) | Rooted products through order 12, with 16,166 choices of tree, block order and rooted type. Checking only the candidate would admit 237 extra tree–size pairs. | [T2](verify_T2.txt) |
| [verify_Mirror.py](verify_Mirror.py) | Two tails on 57 cores with ports, including the direct edge. The 486 attached trees yield 1,146 ordered triples. | [Tails](verify_Mirror.txt) |
| [verify_T34.py](verify_T34.py) | Connected subsets, leaf changes, branch replacements and allocation. The 5,663 leaf positions give 3,047 distinct differences. | [T3 and T4](verify_T34.txt) |
| [verify_threshold.py](verify_threshold.py) | The shifted endpoint in 5,835 configurations through order 16. It separates 21 pairs at common mass equal to the maximum arm order minus four. | [Endpoint](verify_threshold.txt) |
| [verify_profiles.py](verify_profiles.py) | Residual orders on 108,171 configurations through order 19. Two integer encodings retain the coefficients of the symbolic variable. | [Profiles](verify_profiles.txt) |
| [verify_examples.py](verify_examples.py) | Direct edge-subset calculations for the examples and for tests in which a necessary condition is omitted. | [Examples](verify_examples.txt) |
| [verify_switch.py](verify_switch.py) | All 169 parameter pairs with both indices between 0 and 12 in Proposition 10.4, with direct cuts for the eight smallest pairs. | [Switch](verify_switch.txt) |

To inspect one calculation, run its script directly, for example
`python3 -B verify_examples.py`. Keep all files together because several
scripts share the graph and polynomial routines. The sharpness examples
agree on restricted observations and differ in their full cut polynomials.

Released under the [MIT License](LICENSE).
