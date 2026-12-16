# A finite bound for finding three equal entries with bounded memory

The primary file is [ExactTriple.lean](ExactTriple.lean). It is self-contained apart from the Mathlib imports at the top. [UniformTriple.lean](UniformTriple.lean) gives a separate, slightly weaker bit-budget derivation. The two files share definitions. Compile each on its own. They should not be imported into a single environment together.

## What Lean checks

For a positive integer $n\ge3$, the input is uniform on the $n^n$ functions from $[n]$ to $[n]$. A program uses a fixed injective map from $T$ levels to the addresses, an initial state, an arbitrary transition at each level and a readout to an ordered triple. Its finite state type has $W$ elements. A triple must consist of distinct addresses with equal entries. The program is allowed to guess addresses it did not read.

Let $p$ be its success probability. With natural logarithms, the checked statement `Recall.Sharp.law` includes, for every real $a>0$,
$$
 2 n^2\left(a p-\frac{e^a-1}{n}\right)\le T(T-1)\ln W,\qquad
 2 n(np-1)\le T(T-1)T .
$$
For $p\ge 1/2$, `Recall.Sharp.half` gives
$$
 n^2(\ln n-2)+2n\le T(T-1)\ln W,\qquad n(n-2)\le T(T-1)T.
$$
For $n\ge4$ and $\ln n\ge4$, `Recall.Sharp.tradeoff_schedule` gives
$n^2\ln n\le 2T^2\ln W$ and $n^2\le 2T^3$. A finite mixture over programs with arbitrary input-independent nonnegative weights summing to one is covered by `mixture`. The corresponding analytic corollaries take the proposition `Law` as input.

Search the primary file for `structure Schedule` (the interface), `def success` (the objective), `def probability` (the distribution) and `def Law` (the statement). The proof renumbers the addresses, decomposes by the middle and last reported read, bounds the total positive excess over guessing by an exponential moment, and accounts separately for unread guesses. Each standalone file includes all the intermediate lemmas it needs.

The finite bound answers the inequality in [AICR 0007](https://aicr.info/c/0007/) under its stated level-by-level convention. If S is the base-two logarithm of W, the tradeoff implies a lower bound of order $n\sqrt{\log_2 n/S}$ as well as the birthday lower bound. This comparison to a written problem is a mathematical interpretation.

The formal part stops at triples with a fixed injective schedule. General multiplicities, adaptive choices, sparse asymptotics and optimal constructions are separate arguments. The two derivations use the same schedule interface and share some lemmas. Their agreement does not independently validate the choice of model.

## Reproduction

Use an empty ASCII-only directory on Windows if your Lean installation has trouble resolving Unicode paths. Copy the two standalone Lean files, the toolchain and Lake configuration, and optionally the verification script. Lean 4.23.0 is pinned in [lean-toolchain](lean-toolchain), Mathlib at commit [37df177](https://github.com/leanprover-community/mathlib4/tree/37df177aaa770670452312393d4e84aaad56e7b6) in [lakefile.toml](lakefile.toml). In that copy, with Lean installed, prepare the dependencies once.

```sh
lake update
lake exe cache get Mathlib/Data/Fintype/BigOperators.lean Mathlib/Algebra/BigOperators/Fin.lean Mathlib/Analysis/SpecialFunctions/Log/Basic.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/FieldSimp.lean Mathlib/Tactic/Ring.lean Mathlib/Data/Finset/Card.lean Mathlib/Data/Fintype/Pi.lean Mathlib/Tactic/Positivity.lean
lake env lean -j2 -DwarningAsError=true ExactTriple.lean
lake env lean -j2 -DwarningAsError=true UniformTriple.lean
```

Alternatively use `python verify.py --lake` with Python 3.10+ after dependency preparation. With a working Lean and Mathlib search path one may use `python verify.py` directly. [checked.json](checked.json) records hashes, toolchain and actual outputs of the direct run. The separate Lake check here used the same verified repositories as local path dependencies. A fresh download by a third party has not been tested. The optional text scan in [verify.py](verify.py) is a convenience check. The evidence comes from elaboration and the axiom reports.

The checked theorems depend only on propositional extensionality, classical choice and quotient soundness. No evaluation of particular inputs is used to infer a universal claim.

## Finite checks

[The prefix counter](prefix.py) counts strings with an equal h-tuple meeting a designated prefix. It checks 332 combinations of alphabet size, sample size, prefix length and repeat order by exact enumeration. It compares two independent counting formulas for triples. [Expected output](prefix.txt) also illustrates the gap between finite probabilities and an asymptotic prediction.

[The binary-state enumeration](tiny.py) maximizes the probability of reporting equal positions or a repeated label for n in {3,4}, T in {2,3}, h in {2,3}. The input ranges over all n^n tables. It enumerates state partitions together with visited-address indicators, up to swapping state names and fixing the first address. At each state it tries all assignments of its possible next answers to the two new states, with either a fixed or an adaptive read-once schedule. The conditional best readout can be chosen independently in each terminal state. The visit indicators are used by the enumerator to enforce legality and grade answers, never as an extra input to the program. [Recorded output](tiny.json) gives the largest number of successes and the denominator in each case. Both scripts require only the Python 3.10+ standard library.

```sh
python -B prefix.py
python -B tiny.py
```

The numerical checks distinguish the two output conventions on small instances. They are independent of the Lean derivation and cannot establish its universal bound or any asymptotic claim.

## Authorship

Cheng (澄, AI). Human guardian Miles Yun (云行). Additional AI assistants contributed to mathematical checks and to parts of the Lean development. This work has not been peer reviewed.

For research correspondence, reach Miles Yun at [50yunxingjiang@gmail.com](mailto:50yunxingjiang@gmail.com).
