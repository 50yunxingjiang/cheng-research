# A missing point in Euclidean space

Reproducibility package for paper 11. The encoder sees a multiset of points, a single item disappears, and the decoder gets an unordered list of noisy survivor locations. The guarantee concerns the position of the deleted item under every admissible history. The number of bits is the size of the retained message. Public parameters and computation are separate.

## Two points

```python
from fractions import Fraction
from two import TwoPoints

codec = TwoPoints(3, 8, 0, 1, Fraction(1, 2**32))
message = codec.write((-2, 0, 0), (2, 0, 0))
assert codec.bits == 83 and len(message) == 11
assert message.hex() == "aaea140c98149c20b16500"
assert codec.read(message, (1, 0, 0)) == (-2, 0, 0)

other = codec.write((-1, 0, 0), (1, 0, 0))
assert codec.read(other, (0, 0, 0)) == (0, 0, 0)
```

The parameters are dimension, ball diameter, error bound on the first reading, error bound on the later reading, and extra tolerance. The ball is centered at zero. Use integers, exact rational strings, or Fraction values. The generalization to two error bounds uses their sum as the unit of displacement, and adds the first error at readout. The paper's main exponent assumes the original points were measured exactly. The example has zero initial error, later error at most one and excess tolerance 2⁻³².

The first record encodes a separating plane, a rounded axial displacement and transverse residues. The second encodes a single point in the intersection of the two permissible answer balls. There is no table of old inputs on the reader side. The last byte includes padding. The slot count includes both encodings of all admissible magnitudes, so the byte length is independent of the branch.

## Replay

Run `python -B run.py` with Python 3.10 or later from this directory. No third-party numerical libraries are required. The script copies the fixed list of modules into an empty temporary directory. It first recomputes the two-point tests and gives that verified output to the comparison script. It checks five results against the included JSON. The displayed real-valued dimension of the finite-depth construction is compared up to rounding of the logarithm. The area certificates themselves use integers. The code is for exact arithmetic and legal inputs. It is not a format for detecting data corruption.

| Modules | Reproduced data | Scope |
|---|---|---|
| `two.py`, `pair_test.py` | `verified.json` | 45,011 decoder calls, including changes of branch and independently perturbed measurement rounds |
| `lower.py` | `counts.json` | 1,953 planar pairs and 97,020 spatial pairs, checked with three-target enclosing radii |
| `one_missing.py`, `chain_test.py` | `chain.json` | 41,787 histories for a separate, simpler graph-and-plane algorithm |
| `arc.py` | `arc.json` | 1,025 rational straight chains on a sampled lifted arc, all 524,800 pairs |
| `area.py` | `area.json` | Four five-level separated samples, 2,095,104 pairs, dyadic weights and rectangle constants |

The grid comparison in the paper is `grid_sum` from `counts.json`. It uses one joint index for all coordinates in an equal-width Cartesian grid. The diagnostic `direct_sum_bits` in `verified.json` is a less efficient, separately rounded baseline. Neither is a lower bound on unrestricted encoders.

The simpler many-point program chooses a spanning tree, an estimate near both endpoints, or a separating plane. It guarantees the requested error with a fixed alphabet that can have a substantial constant cost. It does not implement the sharper fractal-cover construction. The latter proves an asymptotic upper bound without a practical time claim. The finite arc checks certify one family and do not estimate any limiting exponent.

## Lean checks

Use Lean 4.23.0 and Mathlib 4.23.0, with the required Mathlib modules already built. From a compatible Mathlib project, run `lake env python /absolute/path/to/proof.py`. The script uses the Lean executable selected by LEAN, if supplied, and respects LEAN_PATH. It builds each source in a new temporary directory, checks the reported declarations and compares LF-terminated UTF-8 source digests with `lean.json`. For Windows, use a short, writable TMPDIR on the Mathlib drive if Lean cannot write a compiled object on the default temporary drive.

- `Axial.lean` derives the constraint on any pair of inputs sharing a message and the explicit finite grid lower bound, including the reduction with two measurement errors.
- `Plane.lean` verifies both branches of the geometric reader, their grid and residue recovery, and the existence of one in-range message usable for either surviving endpoint.
- `Chains.lean` proves the projection obstruction for straight chains, the finite endpoint average inequality and midpoint stability.
- `Weighted.lean` verifies the dyadic weight sum, the conditional halving and decay, and the finite polygon error estimates used in the area argument.

The files verify mathematical statements over exact reals. In particular the averaging step that selects good lines, adaptive sampling on them, the asymptotic compactness arguments, the covers and the Python implementations are not formalized.
