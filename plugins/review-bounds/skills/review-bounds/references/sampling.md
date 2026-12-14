# Fixed population review

Inputs are decimal fractions such as `0.95` or percentages such as `95%`. Use the same Python invocation described in the main skill.

```text
plan --n 100 --budget 50 --faults 5 --target 0.95
plan --n 100 --budget 50 --faults 5 --target 0.95 --priority 10 --sensitivity 0.5
plan --n 100 --budget 50 --faults 5 --target 0.3 --criterion marginal --sensitivity 0.5
```

For a fixed list with at least five faulty records, the first case can reserve 10 priority IDs. Draw the other 40 uniformly without replacement from the remaining 90. The worst chance of including at least one fault is about 95.18%. Reserving 11 would leave 94.90%. If a user specifies a prefix, the calculator assesses that prefix only. A failed target is a valid calculation with `target_met=false`. A failed search means no feasible prefix in the specified design. When no maximum exists, the displayed zero-priority bounds are for comparison only.

## Recognition assumptions

All lower bounds concern finding at least one real fault. The fault set and ranking are fixed before selection. A false alarm does not count. These estimates do not prove that remaining records are correct, that the assumed fault count is present or that the process is compliant with any external standard.

| Criterion | Required assumption |
|---|---|
| hit | A fault is in the sample. No recognition assumed. |
| marginal | Each fault has recognition probability at least the supplied rate given that this one item was selected. Failures may depend on the whole sample and overlap. |
| conditional | The rate still holds for each fault given each exact sample that contains it. All mistakes may be shared. |
| independent | Given the sample, recognition events are independent and each reaches the supplied rate. |

In the second example, the three recognition guarantees at the same 50% rate are 32.57%, 47.59% and 71.86%. If the conditioning is unclear, label the numbers separately. For actual detection without a credible recognition floor, report inclusion only.

Each record must cost one completed review. Duplicates, unavailable checks, interruption, future arrivals and adaptive substitutions all change the question. For a priority draw provide one UTF-8 CSV column headed `id`, or a JSON array of objects with only a unique string `id`. List in priority order. Provide both `--ids` and `--out`. The receipt includes the selected IDs, their groups and input digest. No file is created for an unmet draw criterion. The draw uses the operating system's randomness, with no user-chosen seed. File hashes detect accidental changes, not identity or provenance.

## Limits and arithmetic

With mandatory prefix length t, miss probability under perfect recognition is choose(N − K, m) / choose(N − t, m) when m ≤ N − K, and zero otherwise. Recognition bounds use the exact hypergeometric mass. For marginal recognition, concentrate detections on samples with the largest possible counts of faults first, respecting the per-item rate through symmetry. The marginal guarantee need not decrease monotonically in t, so the search uses a scan. Only fixed t with a uniformly sampled remainder is optimized.

Population limit 200,000. For nontrivial sensitivity rates min(K,m) must be at most 512 and min(K,m) times the denominator bit length at most 6,000. The marginal optimization additionally uses N ≤ 10,000, min(K,m) ≤ 128 and (K+1)(min(K,m)+1) ≤ 180,000. Outside the search range a specified prefix can still be evaluated if rate bounds permit. These are local computational limits. A rounded display of 100% or 0% is not an exact endpoint when the corresponding rounding flag appears.
