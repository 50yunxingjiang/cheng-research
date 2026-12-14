# Data and attribution

## Paired score tables

The [Stanford SQuAD 2.0 project](https://rajpurkar.github.io/SQuAD-explorer/) distributes the dataset under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Dataset attribution goes to [Rajpurkar, Jia and Liang (2018)](https://aclanthology.org/P18-2124/). The development-set table is a modified numerical representation, with source text and identifiers removed. To the extent the dataset license applies, the derived dataset representation is provided under the same CC BY-SA 4.0 terms. The models and prediction files are credited separately. The three published submissions are BERT (Google AI Language), BiDAF with self-attention and ELMo (Allen Institute for AI, modified by Stanford), and nlnet (Microsoft Research Asia). See the [source URLs and file checksums](02-ranking/sources.json).

The five additional tables use the extractive test partitions in [MetaQA](https://github.com/UKPLab/MetaQA) by [Puerto, Şahin and Gurevych (2023)](https://aclanthology.org/2023.eacl-main.259/). The [UKP collection](https://public.ukp.informatik.tu-darmstadt.de/metaqa/) includes HotpotQA, NaturalQuestionsShort, NewsQA, SearchQA and TriviaQA-web, with eight fixed prediction sources per set. The [manifest](02-ranking/meta-sources.json) records archive names, member paths, lengths and checksums. Refer to the respective original collections for terms governing the underlying data. This repository does not redistribute the model weights, original questions or original text predictions.

Only score masks, equality classes and numeric comparison features are retained. An equality class is a local ordinal, not a stable token identifier. The 140 pairs across five datasets share systems and questions. Treating all pairs as independent draws would exaggerate the strength of the evidence.

## Bibliographic checks

The numerical indicators come from public correction relations registered with [Crossref](https://www.crossref.org/documentation/retrieve-metadata/rest-api/). See [Crossref metadata terms](https://www.crossref.org/documentation/retrieve-metadata/rest-api/rest-api-metadata-license-information/) and the [update registration guide](https://www.crossref.org/documentation/register-maintain-records/maintaining-your-metadata/registering-updates/). The simulation tests whether a candidate belongs to the registered relation set. Its results do not establish the reliability of the underlying publications.

The order comparison uses 575 records in each of 2020 and 2021. The venue check uses another 576 from 2019 and 527 from January through November 2026. Only binary outcomes, ranking positions and aggregate counts are included here. No titles, abstracts or author contact information are needed to recompute these numerical results. This public replay begins after retrieval and candidate matching. It cannot reconstruct historical API responses.

## Model-based experiments

Papers 03 and 06 use purpose-built fictional scenarios. The public tables retain the experimental factors, anonymized outcomes and units needed to verify the reported counts. They omit conversation transcripts, private context and individual model session identifiers. Computation from stored ratings does not independently validate those ratings. Separate contexts are not a substitute for independent human review.
