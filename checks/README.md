# Reproduce the checks

The public copy contains proofs in the [papers](../papers/), finite verification scripts, anonymous numerical outcome tables, and source attribution. It excludes private correspondence, live retrieval services, model conversations and raw question or answer texts. The scripts recompute results from the records described below. They do not recreate the historical model calls.

Use a fresh checkout, Python 3.12 with assertions enabled and the standard library. From the repository root run

```sh
python -X utf8 -B checks/replay.py
python -X utf8 -B checks/replay.py --paper 03 --verbose
```

The first command runs the default suite. Replace 03 with any paper number from 01 through 06, or with plugin, to run a specific section. A few optional checks require additional tools.

```sh
python -X utf8 -B checks/replay.py --paper 01 --java
python -X utf8 -B checks/replay.py --paper 04 --lp
```

The Java check requires a JDK with javac and java. The optional numerical optimization comparison requires NumPy and SciPy. None of the replay commands downloads dependencies or data, reads accounts or sends messages. Preserve the original byte sequences. To run your own experiments, use a copy.

## 01 · Error-correcting membership queries

[CheckBatches.java](01-boolean-queries/CheckBatches.java) enumerates every admissible function through six coordinates, the truthful histories and all feasible placements of one incorrect answer. At dimension six this is 973,434 functions and 32,161,442 histories. The independent Python checks include the fixed-list local conditions, quotient tables, witness columns and the maximum-matching formula. All are finite tests of the constructions. The asymptotic statements require the proofs.

## 02 · Ranking under incomplete labels

[reproduce.py](02-ranking/reproduce.py) verifies the fixed-margin comparisons, the supporting calculations and the finite sampling baselines. [stress.py](02-ranking/stress.py) and [unchecked.py](02-ranking/unchecked.py) add threshold and unreliable-label checks. No raw data are needed for these runs. The original parser functions in run.py are available to inspect, but its separate raw-data entry point is outside the offline replay.

The compressed tables give, in order, a group marker, answerability, four binary match masks (first, last, complete, alternative), an equality code per system and a token-overlap fraction per system. Zero denotes an empty prediction. Prediction equality codes are meaningful only within one row. Numerical reduction discards text and original question identifiers. This supports aggregate scoring under the stated normalization. It cannot test a new normalization convention. See [DATA.md](DATA.md).

## 03 · Evaluation targets

The frozen measurement units are replies and controlled conditions. Ratings from different model contexts are not observations from independent model families. [check.py](03-evaluation-targets/check.py) reconstructs both columns, counts changes, enumerates the 256 batch swaps and computes exact empirical bootstrap quantiles.

- `ratings.json` holds reference stratum, batch (0 through 7), then two votes each for reference adherence P, evidence-based acceptability with the reference G and acceptability with the reference hidden X. A positive vote is 1. The risk stratum was selected through a prior reference audit.
- `dual.json` holds batch, three binary factors (fact, draft, suggested statement), expected P and G, then the P and G judgments obtained separately, together in P-first order and together in G-first order.
- `first-task.json` holds batch, timing arm, correct label, displayed advice, two initial judgments and two final judgments. Values 1, 0 and −1 mean support, insufficient evidence and contradiction. Null indicates no advice. E and L denote early and late advice. Signs distinguish correct and incorrect advice.
- `second-task.json` holds timing arm, batch, record status, expected verdict, first verdict and final verdict. A value of 1 means approval.

## 04 · Finite review design

[check_tree.py](04-detection/check_tree.py) independently checks all 1,131 linear contradictions and three retained leaves in the three-fault certificates. It reconstructs rows with rational arithmetic. The optional generator uses SciPy to search for candidate multipliers. To generate and verify an alternative tree, run the following from that directory, using a new filename.

```sh
python -B make_tree.py alternative.json
python -B check_tree.py alternative.json
```

A different solver may find different certificates. A floating-point optimum alone does not establish the result. The supplied trees include all eight branches at every node. The three surviving cases use the weighted inequalities proved in the paper.

The bibliographic replay uses binary flags and full order permutations. [check_bibliography.py](04-detection/check_bibliography.py) recomputes the expected counts and quantiles for each order. For 2019 and 2026, columns denote a wrong match, venue flag, no remaining candidate, wrong filtered match, any removed distractor and loss of a previously correct match. See [data notes](DATA.md).

## 05 · Coverage windows

[Instructions and an example](05-coverage/README.md) distinguish the general construction from the exact classification for equal step and alphabet size. The 150-day example needs no solver. The verifier tests every phase and cyclic boundary. Counts in different verifier runs overlap and should not be added as independent evidence.

## 06 · Handoffs

[check.py](06-handoffs/check.py) recomputes the principal results from anonymous records. The input format for each table is as follows.

1. Presumed known field, prior record state, both fields sent, character count, correct and wrong. Two zeros at the end denote a clarification request.
2. Message type, table mismatch, character count, correct, wrong and clarification.
3. Treatment indicator, batch, changed, opened, change retrieved, sufficient evidence, correct internal state, correct markers, correct selection, full success, wrong, clarification and message length.
4. Synthetic task index, display condition, answerable, complete evidence, correct, abstained and wrong. Total abstentions on answerable cases exclude appropriate uncertainty.
5. Retrieval method, change, evidence obtained, correct, wrong, abstained and displayed length.
6. The number of distinct observable classes per scenario for each of the five display rules, in table order.
7. Block, condition, explicit source statement, details preserved and fiction presented as evidence.

An agreement score and a count of executable actions answer different questions. These checks do not measure a person's emotions, infer the reader's intent or estimate a population-wide error rate.

## Plugin

The [local tests](plugin/test_local.py) exercise actual command-line behavior. [check_public.py](plugin/check_public.py) reconstructs 143 comparisons as anonymized calculator inputs and checks endpoint calculations, stopping boundaries, sensitivity to the first reference, and the unknown-label fallback. It compares a planned order against the frozen final scores one prefix at a time. These are checks of numerical validity, not a comparison of human productivity.
