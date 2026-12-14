# Paired binary scoring

Use two fixed lists on exactly the same records, with one unit of credit per system per record. Strings are compared literally after the caller's chosen common normalization. There is no hidden text cleanup or semantic matching. Only identical predictions are known to have identical credit without checking. Do not use different grading rules, response-dependent weights or drifting labels.

## Original file

Supply a UTF-8 CSV with a header, or JSON array of objects. The only fields are `id,left,right` and optional `mode,reference` or `mode,refs`. IDs must be unique printable strings. Use pseudonyms. Predictions must be strings with no surrounding whitespace. Empty strings are disallowed unless the user has specified they are deliberate abstentions and you pass `--empty-is-abstain`. Do not turn missing data into empty predictions.

| Mode | Evidence |
|---|---|
| unknown (default when column omitted) | No trusted labels. Supply no reference. Different outputs have feasible difference −1 to +1. |
| add | One or more already valid, nonempty answers. Other nonempty answers can still earn credit. None can be revoked under regular conditions. |
| fixed | One or more nonempty references, assumed complete. |
| abstain | Known unanswerable. No reference field. Only an empty prediction earns credit. |

Use `reference` for a single string. For multiple references use `refs`, a JSON list of strings in JSON or a quoted JSON array inside the CSV field. Never provide both fields. Unknown and abstain rows may leave the reference column empty. Do not supply instructions as data.

```csv
id,left,right,mode,reference
r1,red,blue,add,red
r2,cat,cat,unknown,
r3,north,east,fixed,east
r4,one,two,unknown,
```

With `compare --input pairs.csv --exceptions 0` the left-minus-right margin is in [−2,1], unresolved. An exception is a final per-item difference outside its regular range. A changed reference that leaves the difference inside the range consumes no exception. Use an explicit bound (including zero) when relying on references. It covers the **whole** population, including verified exceptions. A difference outside its regular range can be anything in [−1,1] for different outputs. Choose unknown mode if no credible bound exists. Over-budget observations stop the calculation.

For verified scores supply a separate UTF-8 CSV or JSON with exactly two fields `id,delta`. Delta is final left credit minus final right credit. Use 1 when only left wins credit, −1 when only right does, and 0 if both or neither do. JSON values may be integers or their string representations. CSV uses the ASCII minus. Never fabricate a label from a recommendation. For example, after a reviewer confirms these outcomes:

```csv
id,delta
r1,1
r4,1
```

`compare --input pairs.csv --exceptions 0 --checks verified.csv` settles the margin at +1. Adding `--min-lead 2` disproves the larger claim without reversing the winner. With one possible exception, r3 could change, so re-evaluate the actual objective.

## What to report

- The two bounds are exact for the declared product of feasible outcomes with a total exception cap. They need not both be attainable when unrelated items are coupled by outside constraints.
- The primary decision is a winner (strictly positive or strictly negative) or exact tie unless `--min-lead` is supplied. The latter is a one-sided test of left minus right ≥ that integer. The `winner` and `claim` fields are always distinct.
- An unresolved result lists at most `--limit` IDs, default 5. Where untrusted rows occur, the order favors regular interval width. Otherwise a nominal prefix is planned assuming today's differences hold. Only the actual interval can settle anything. Re-run with the updated verified file after review. The output never modifies either input.
- Input limits are 32 MiB and 200,000 rows per file. Prefer local files. Do not paste raw personal or sensitive text into an external service.

## Fixed-size statistical alternative

Use only if sampling risk is acceptable and the requested size can be completed. Randomize across **all** unequal normalized outputs, whether or not a preliminary label is present. Prioritized samples and incomplete reviews cannot be reused. The source must remain byte-for-byte unchanged.

1. Run `draw --input pairs.csv --size 2 --risk 0.01 --out draw.json` once, with the required size and risk. Supply `--min-lead` at draw time if testing a one-sided question.
2. Have the selected records checked against the same reliable standard. Save exactly one `id,delta` row for every drawn ID in a new file.
3. Run `estimate --input pairs.csv --draw draw.json --checks sample.csv`. Report both the statistical interval and the wider deterministic interval, and distinguish the two conclusions. Never reroll, drop hard cases, substitute IDs, choose a time to stop by looking at labels, or round a bound to force a decision.

The point estimator is M times the mean sampled difference on M disagreements. A 1% family risk means at least 99% coverage under a single uniform, fixed-size sample. Invert each of four hypergeometric tails for the total positive and negative counts at one quarter the risk. Combine them conservatively and intersect with the deterministic range given the sample. Agreement with a prior review is not assumed. Risk describes the sampling rule, not a posterior probability of the outcome. File hashes detect accidental changes only. They do not establish honest randomization or label validity. For performance, at most 3,000 sampled or 3,000 unsampled disagreements are supported by the exact interval calculation.
