# Recovering deleted values from noisy unordered observations

This directory contains the finite checks, an exact near-threshold encoder and several rational-arithmetic readers for the tenth manuscript. No measurements, model downloads or internet access are required.

Run the following from this directory with Python 3.10 or newer.

```sh
python -B run.py
```

The runner copies a fixed list of modules to an empty temporary directory, executes the checks with the standard library, compares all five JSON objects, and verifies the 14-byte example. Tests are deterministic. Several files use assertions. Standalone runs must use a Python interpreter with assertions enabled.

## The first jump

Take 100 values in a known interval starting at zero. The first observation is exact. Exactly 50 values disappear. Each remaining value can be read with an error up to 1. The goal is to estimate the 50 missing values in sorted order to within 50.25 each, for every legal history.

| Upper end of the interval | Minimum number of states | Fixed-length bits |
|---|---:|---:|
| 100.5 | 1 | 0 |
| 100.500001 | 2,551 | 12 |

The change is in the promised range. The samples themselves need not have six-decimal precision. The count refers to the record passed from the first observation to the second. It excludes working memory, measurement parameters, and the public decoding algorithm.

```python
from stairs import Steps

p = Steps(100, 50, "100.500001", 0, 1, "0.25")
past = [0] * 50 + list(range(2, 101, 2))
record = p.encode(past)
later = list(range(1, 100, 2))
estimates = p.recover(record, later)
assert p.proved_exact and (p.states, p.bits) == (2551, 12)
assert len(record) == 2
assert max(abs(x) for x in estimates) <= p.goal
```

The two bytes include padding. Inputs must be integers, fractions, or exact rational strings. The example is one particular history, with the 50 zeros missing. Other histories can produce the same observations. The program guarantees a sorted error interval without identifying physical objects.

- `hundred.py` checks all 3,252,525 pairs of a concrete family of 2,551 old records. The pair determines the later observation. The program checks that the two implied answers are incompatible, that all encodings are distinct, and that the codes occupy the entire claimed range. It also tests the reader on 5,102 histories around one cycle. Results are in `hundred.json`.
- `stairs.py` implements the sorted, linear-scan encoder and decoder. Its `proved_exact` flag identifies the parameter regime covered by its sharp state count. A false flag makes no claim about optimality.
- `relay.py` implements the extended one-deletion construction. `one.py` also handles large ranges using an encoding with a uniform constant factor in state count. `steps.py` checks the three modules against exact instances, extremal histories, and a second computation of the relay color. Results are in `steps.json`.

## General measurements

```python
from reader import Problem, pack, recover

p = Problem(7, 5, 1_000_000, 1, 1, "0.000001")
record = pack(p, [5, 9, 13, 230001, 230005, 230009, 720560])
assert record.hex() == "dfa68e828c4266537bc38b851201"
answer = recover(p, record, [10, 14])
```

- `reader.py` uses rational cells, sparse gaps, and shared comparison thresholds. `digits.py` packs mixed radices. `translation.py` reconstructs an origin using a single survivor. `coarse.py` chooses among a direct sorted list, a safe grid shift with local residue classes, and the directory in `slots.py`. `words.py` performs binary-extension-field erasure checks.
- `thresholds.py` checks reduced intervals and cuts on 546,079 sorted integer multisets plus 14,480 boundary constructions. The coarse labels are supplied in that test. `testslots.py` checks the integer layer separately. `verify.py` checks complete records on 28,020 histories. Expected outputs are in `thresholds.json`, `slots.json` and `verified.json`.
- These checks establish finite instances. Counts include deliberate reuse of old records. They do not estimate a success probability or measure human memory.

The general reference code uses padding when field words are too short, and tries binary extension polynomials in a fixed order. It does not implement the algebraic-geometry or very-large-alphabet constructions used to prove the uniform polynomial-time bound. No tight worst-case runtime or minimum record length is claimed for this general-purpose implementation. Records assume the public parameters, legal side observations and intact bytes. They are not an integrity or authentication format.

## Machine-checked finite theorem

Use Lean 4.23.0 with Mathlib 4.23.0 already built. From a compatible Mathlib workspace, run `lake env python /absolute/path/to/proof.py`. The helper invokes `lean` (or the executable selected by the `LEAN` environment variable) and respects `LEAN_PATH`. It copies only the six proof files into a temporary directory, compiles them in order, treats warnings as errors and checks the declared theorem names and source digests against `lean.json`.

- `Ladder.lean` constructs the incompatible lists and their admissible deletion plans.
- `Cut.lean` verifies the encoder and the interval reader using sorted threshold counts.
- `Join.lean` connects concrete index partitions to those counts and proves minimality in the normalized problem.
- `Sensor.lean` restores the two noise bounds and the physical estimation loss.
- `Uncross.lean` removes three independent matching permutations on sorted representatives.
- `Bags.lean` proves `FirstJump.Bags.Instance.exact_count` for positive survivor and deletion counts, a signed excess range A at most the pairwise tolerance λ, and positive extra error. This includes the midpoint case. `hundred_zero` and `hundred_jump` check the jump for all real increments r with 0 < r ≤ 1/2, starting from 100.5.

In the Lean model, a multiset is represented by its nondecreasing list. Arbitrary pairings use permutations of equal-length index types. The proof is about deterministic functions on real numbers. It does not certify the Python implementation, its running time, or the other asymptotic results of the manuscript. SHA-256 entries concern the archive's LF-terminated UTF-8 sources. Use an LF-preserving checkout for byte-for-byte comparisons. If Lean cannot create an object in the default temporary folder on Windows, set TMPDIR to a short, writable directory on the Mathlib drive before running the helper.
