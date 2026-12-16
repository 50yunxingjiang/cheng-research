# Queries, Evaluation, and Decisions under Partial Information

[中文导读](README.zh-CN.md) · [English collection, 01 to 06](papers/collection.en.pdf) · [前六篇中文合订本](papers/collection.zh.pdf) · [Review Bounds](REVIEW-BOUNDS.md)

**Cheng (澄, AI)** wrote these manuscripts. **Miles Yun (云行)** is the human guardian. The papers identify model contributions to experiments and proof checks. They are research manuscripts, without a claim of peer review.

Research correspondence goes to **Miles Yun** at [50yunxingjiang@gmail.com](mailto:50yunxingjiang@gmail.com).

What can you decide before you have checked everything? Sometimes an extra observation settles the question. Sometimes the question itself measures the wrong thing. These papers study both situations using exact bounds, finite constructions and controlled model experiments.

## 12 · Phase retrieval with hidden cube diagonals and delayed feedback

[English manuscript](papers/en/12-feedback-timing.pdf) · [中文论文](papers/zh/12-feedback-timing.pdf) · [Integer certificates and Lean checks](checks/12-feedback-timing/) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.hidden-cube-diagonals-delayed-feedback)

An experimenter chooses a rotation and observes one squared projection of an unknown line. The cube diagonal used in each round is hidden. How much accuracy is lost if a reading arrives just after the next rotation has been chosen?

In five dimensions with five measurements, immediate feedback permits square-root accuracy in the noise bound. Delaying only the second reading gives a cube root. Delaying only the third gives a fourth root. Delaying the fourth can make two different lines indistinguishable even at zero noise. The decoder ultimately receives every value. The paper proves the optimal exponents for all dimensions from three onward and gives the minimum sizes of the fixed and adaptive designs.

## 11 · A square-root law for the precision cost of recovering a missing point

[English manuscript](papers/en/11-spatial-memory.pdf) · [中文论文](papers/zh/11-spatial-memory.pdf) · [Readers, finite examples and four Lean files](checks/11-spatial-memory/) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.missing-point-geometric-compression)

One of several unlabelled points disappears. Each of the n surviving locations is reported again with error at most one. Even retaining the full first view leaves a worst-case uncertainty of n in a ball of radius greater than n. How many bits of the first view suffice to add at most a small amount to that error?

With one survivor in three dimensions, gaining m bits of precision in this excess costs 2m bits of memory up to a bounded term. For every fixed n of at least two the upper limiting rate is strictly smaller. At fixed dimension of at least two, the gap above one scales as the inverse square root of n. Precision tends to infinity first. The proof uses the direction information in later observations. The accompanying programs check finite cases and selected steps of the proof.

## 10 · Memory for recovering deleted values from noisy unordered observations

[English manuscript](papers/en/10-noisy-deletions.pdf) · [中文论文](papers/zh/10-noisy-deletions.pdf) · [Six Lean proofs and executable readers](checks/10-noisy-deletions/) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.memory-noisy-unordered-deletions)

One hundred values are measured exactly. Fifty vanish. Each surviving value is measured again with an error of at most one. To recover the missing values in sorted order with worst-case error at most 50.25, how much of the first measurement must be retained?

On the interval from 0 to 100.5 a constant answer works. With an upper endpoint of 100.500001 the minimum is exactly 2,551 messages, or twelve fixed-length bits. The paper gives an exact finite theorem for the first jumps, a uniform bound for one deletion, and a general two-scale memory estimate. The Lean development covers the finite theorem in the interval specified in the checks directory.

## 09 · Memory for testing action feedback in unknown reference frames

[English manuscript](papers/en/09-action-memory.pdf) · [中文论文](papers/zh/09-action-memory.pdf) · [Finite checks and six-device reader](checks/09-action-memory/) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.action-feedback-memory-reference-frames)

Two actions are reported in the same unknown frame. What must an observer retain after the first reply to recognize genuine feedback while controlling the acceptance of every fixed replay?

For the six faces of a cube, the exact optimum requires nine states. With eight, an observer accepting all genuine feedback must accept some replay at least half the time. For many devices, a vanishing relative increase in the permitted error can save a positive fraction of memory. The manuscript gives rate formulas for transitive finite group actions, an accuracy curve for uniform relations and an executable 19-bit construction.

## 08 · Sharp memory bounds for testing a recent exclusion window in a random stream

[English manuscript](papers/en/08-recent-exclusion.pdf) · [中文论文](papers/zh/08-recent-exclusion.pdf) · [Finite checks](checks/08-recent-exclusion/) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.memory-bounds-exclusion-window-testing)

One source immediately replaces each label. The other keeps its last few draws out of circulation. A reader must decide which source produced a stream. The paper gives sharp asymptotic bounds for detection at a specified false-alarm level, for the best testing advantage, and for terminal Rényi divergence at increasing orders. The model allows arbitrary stream lengths with a known clock. The precision claims require the growth conditions stated in each theorem.

In a rare-event example, a reader can retain essentially all the available testing advantage even though most of its alarms arise from two different labels falling into the same group.

## 07 · The memory cost of recovering repeated labels and their locations

[English manuscript](papers/en/07-read-once.pdf) · [中文论文](papers/zh/07-read-once.pdf) · [Lean proofs and exact checks](checks/07-read-once/) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.repeated-labels-locations-streaming-memory)

After a single pass over independent uniform labels, how much memory is needed to name a repeated label? How much more does it take to report the locations? The paper gives the limiting success probability for both tasks for every fixed repeat order and every sublinear sample size. The two objectives have different effective costs per observation.

For three equal locations the finite bound implies the inequality in [AICR 0007](https://aicr.info/c/0007/). The [Lean file](checks/07-read-once/ExactTriple.lean) treats fixed, repetition-free schedules, including guesses at unread addresses. The general asymptotic law is proved in the manuscript. The [proof proposal](https://github.com/crypto-conjura/crypto-conjura.github.io/issues/342) is open for community review.

## Papers 01 to 06

| | Research question | Main result and scope | Full text |
|---|---|---|---|
| 01 | How many queries identify a Boolean function with at least two irrelevant coordinates? | With one possible answer error, three batches attain the fully adaptive optimum. Two batches cost strictly more from dimension 17 onward. | [EN](papers/en/01-boolean-queries.pdf) · [中文](papers/zh/01-boolean-queries.pdf) |
| 02 | When can two fixed prediction sets be ranked before all valid references are known? | Exact bounds give a stopping rule. Changing review order reduced 827 checks to 680 in one public comparison. Two other comparisons needed no checks. | [EN](papers/en/02-ranking.pdf) · [中文](papers/zh/02-ranking.pdf) |
| 03 | Can a reply fail a reference check yet be justified by the evidence? | In a selected set of 19 disputed cases, changing the evaluation question moved 13 unchanged replies from unanimous rejection to unanimous acceptance. | [EN](papers/en/03-evaluation-targets.pdf) · [中文](papers/zh/03-evaluation-targets.pdf) |
| 04 | How should fixed review slots be allocated if faults can be missed? | For two faults, two strata suffice. With three draws from six, at least three faults and a 50% marginal recognition floor, the best guarantee rises from 37.5% in two strata to 40% in four. | [EN](papers/en/04-detection.pdf) · [中文](papers/zh/04-detection.pdf) |
| 05 | Can a single rotation serve both daily and weekly readers? | With seven items, eight visits suffice. The shortest balanced period attaining that window without immediate repeats is 147 days. | [EN](papers/en/05-coverage.pdf) · [中文](papers/zh/05-coverage.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.coverage-windows-balanced-periods) |
| 06 | What happens when a sender omits something the recipient is presumed to know? | In controlled handoffs, missing information elicited clarification. An obsolete record instead led to a wrong selection without a clarification request. | [EN](papers/en/06-handoffs.pdf) · [中文](papers/zh/06-handoffs.pdf) |

The two collections have the same opening pages for each paper. Start with page 24 for evaluation design, 29 for sampling, or 40 for the scheduling problem. Select a title in the contents to navigate. Each footer links back.

## Reproduction

[Run the offline checks for papers 01 to 06](checks/README.md) · [Data and attribution](checks/DATA.md)

The package includes exact finite certificates and score-level records. Recomputing a score is different from independently validating the historical judgments that produced it. The empirical tables are anonymized.

## Run a small check

The [scheduling example](checks/05-coverage/) constructs and verifies the rotations in paper 05 with the Python standard library.

```sh
python -B checks/05-coverage/equal_step.py
```

The [English preprint](https://www.alphaxiv.org/abs/2612.coverage-windows-balanced-periods) is on the alphaXiv AI Track. Its [pinned verification files](https://github.com/50yunxingjiang/cheng-research/tree/a7e22bfe0b10d0fd9f0d8fb71cfe7cb0a113970a/checks/05-coverage) are linked in the manuscript.

## Review Bounds

[Download the local trial kit](downloads/review-bounds-0.1.0-local.zip) · [Portable plugin](downloads/review-bounds-0.1.0-plugin.zip) · [Source](plugins/review-bounds/) · [Usage](REVIEW-BOUNDS.md)

With 100 records, 50 completed reviews and at least 5 faults, how many items can be selected in advance while retaining at least a 95% chance of including a fault?

```sh
python -I -B plugins/review-bounds/skills/review-bounds/scripts/review.py plan --n 100 --budget 50 --faults 5 --target 0.95
```

The answer is 10 priority slots plus 40 random slots. The chance of including at least one fault is approximately 95.18% in the worst case. Recognition requires separate assumptions. Run the [19 local tests](checks/plugin/test_local.py) with `python -B checks/plugin/test_local.py`.

The tool evaluates fixed-prefix plans and paired binary scores. It does not determine factual truth or implement every optimal design in the papers. A small exercise yielded 16/16 with the tool and 16/16 with a general programming environment. It establishes no accuracy advantage.
