# Phase retrieval with hidden cube diagonals and delayed feedback

Checks for paper 12. In each round the experimenter sets a rotation. One direction is then selected from the rotated cube diagonals. The experimenter gets a single squared inner product with an unknown unit vector and never sees the selected diagonal. A direction and its negative are identified. The model has a fixed dimension and a worst-case bound on the error in each reading.

## How to reproduce the finite calculations

Run `python -B run.py` in this directory with Python 3.10 or later and NumPy. The recorded run used Python 3.12 and NumPy 2.3.5. Keep assertions enabled. Nothing needs to be downloaded by the program. The run compares the recomputed outputs with the four JSON files below. It also checks the source digests for two Lean modules.

### An ambiguous prefix

`pair.py` constructs a pair of different lines that agree on the first four frames of the explicit five-frame example. To make the example easy to read on a plot, the program considers a finite family of witnesses and takes the one of least common squared norm subject to two display conditions. Its absolute cosine must be less than 2/3 and its two sets of possible fifth readings must have gap greater than 1/50. These are illustration choices, not assumptions in the lower bound. See `pair.json` for the integer representatives, label indices, shared readings and all eight alternatives for the last reading.

### A fixed, nonadaptive menu in three dimensions

The five rotations in `fixed.json` use quaternions in scalar-first order. Integer matrices represent the rotations with a common row scale. The squared projections in `pair.json` use unit directions, so they include division by three. The algebraic tests below can clear a common nonzero scale from each row.

Each frame gives 4 choices for the first hidden label, 4 for the second and 2 signs when a pair of squared readings is equated. Reversing all relative signs together reverses the second candidate vector, so the first sign can be fixed. The resulting 16,777,216 cases include those with zero projections. If at least three rows directly equate the same two projected labels with the same relative sign, independence of those three directions forces the two unit inputs to agree up to sign. This accounts for 538,624 cases.

For every other branch form the five-by-six comparison matrix C with rows (a, sb), where a and b are the two directions and s is a relative sign. Let J be diagonal with entries (1,1,1,-1,-1,-1). A collision would put two equal-norm vectors into the kernel of C. When the determinant of C J Cᵀ is nonzero, the kernel is one-dimensional and its vector of signed maximal minors has unequal squared norms in the two halves. This follows by expanding the determinant by Cauchy–Binet.

* `panel.py` computes that determinant through a hollow five-by-five matrix. It uses arithmetic modulo 536870909, reducing intermediate products before the next multiplication. A nonzero residue certifies a nonzero integer. No primality assumption is needed. The code includes exact integer elimination for remaining cases and 2,176 direct cross-checks. It also tests the finite nondegeneracy conditions for local inversion.
* `cross.py` computes the six signed minors by a separate three-row and two-row expansion modulo 469762049. Its only input from the first result is the five quaternion tuples. See `cross.json`.

Both calculations exclude the remaining 16,238,592 branches. The checks certify a fixed five-frame design. The theorem about adaptive menus uses a dimension argument. We do not assert that these particular five quaternions satisfy the uniform adaptive selection conditions.

### Higher-order residuals

`examples.py` and `powers.json` give rational unit-sphere corrections in dimensions four and five. The unperturbed square readings are equal for two opposite perturbations before correcting the norm. A mixed term of degree three can survive in dimension four. For the five-dimensional example the mixed term vanishes. The program checks the exact readings, distances and residual orders at nine parameter values per dimension. Illustrative rows can each be realized by rotating a normalized cube diagonal. The examples do not prove a lower bound for arbitrary strategies.

## Scope of the Lean checks

Use Lean 4.23.0 and Mathlib 4.23.0. Within a compatible Mathlib checkout with its dependencies built, run `lake env python /absolute/path/to/proof.py`. Set the environment variable LEAN to select the executable if necessary. Use a short writable temporary path on platforms with restrictions on output paths. The script checks both modules from source in a new temporary directory, treats warnings as errors and compares the reported declarations and LF-normalized UTF-8 source hashes with `lean.json`.

* `Cubes.lean` extracts mixed coefficients on a square face, proves the simultaneous nonzero projection lemma and derives a positive uniform margin by compactness. The statements use cube coordinates and a pair of orthonormal test directions.
* `Mismatch.lean` proves existence of the small unit-norm correction under an explicit quadratic norm identity and nondegeneracy assumptions. It bounds the separation with either choice of global sign and checks the exact, cubic and quartic residual estimates.

The scripts check twelve named declarations. The reported dependencies are propositional extensionality, classical choice and quotient soundness. The selection of an entire measurement history, the subspace and matrix constructions, the semialgebraic argument, the adaptive upper bounds and the full theorems have not been formalized. The Python programs have not been verified in Lean.
