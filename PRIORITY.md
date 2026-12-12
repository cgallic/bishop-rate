# The logarithmic cost of maximality for nonattacking bishops

## Claim and attribution

Connor Gallic initiated and directed the discovery search and required a complete Lean proof. OpenAI ChatGPT (Codex) selected the bishop problem, developed the mathematical arguments, wrote the Lean code and explanatory text, ran the checks, and carried out the literature screen. The proof was machine-checked in Lean 4.19.0. No independent human peer review is claimed. The project date is 12 December 2026 in Puerto Rico. A local date is not independent evidence of publication priority.

## Closest prior result

Haobo Ma and Wenlin Zhang, [The OEIS maximal-bishop growth conjecture: an extension of Arshon's enumeration](https://doi.org/10.5281/zenodo.24487649), manuscript dated 17 November 2026, Zenodo record dated 24 November 2026. See [the full paper](https://zenodo.org/records/24487649/files/note-v2.pdf), Theorem 1 on page 2. The downloaded PDF matched the record's MD5 checksum cf60ecc4ab59f98b124b30fa16e51c07.

Their a(n) is our M(n). A(n) is the number of all nonattacking subsets on the fixed board, empty set included. They refuted the earlier conjecture and gave a common leading growth estimate. In particular, log(A(n)/M(n)) = o(n) and the nth root of M(n)/A(n) tends to one. Both a constant fraction and exp(-sqrt(n)) would meet that last condition. The theorem does not by itself settle the fraction's limit.

Our result determines the smaller gap. For K log K = n, K > 1, the absolute error in approximating log(A(n)/M(n)) by 4 sqrt(K) is bounded by 192 log n for every n at least 5. The normalized logarithm tends to 4. Consequently M(n)/A(n) tends to zero, faster than any fixed inverse power of n and slower than exp(-cn) for any fixed c > 0. The last decay comparisons are mathematical consequences of the formal result. The formal declarations are Bishop.triangles, Bishop.fullResult, Bishop.squareBound and Bishop.limitFour.

## Related work and limits of the claim

- [OEIS A146304](https://oeis.org/A146304) and [A201862](https://oeis.org/A201862) record the counts. We do not claim the sequences or the first refutation of their associated conjecture. See also [the trureturing record](https://www.trureturing.org/research/oeis-a146304-maximal-bishop-growth-refutation/).
- R. W. Robinson, [Counting arrangements of bishops](https://doi.org/10.1007/BFb0097382), studies prescribed-size arrangements. The present counts range over every size.
- Eric Clark and Matthew Zeckner, [Simplicial complexes of triangular Ferrers boards](https://doi.org/10.1007/s10801-012-0385-x), give the intertwined partition interpretation and enumeration. See [A290615](https://oeis.org/A290615) with a one-position index shift. The balanced two-part count also appears as [A023997](https://oeis.org/A023997), block permutations. Those counting objects are prior work.
- The present approach uses finite word-counting inequalities. The candidate new contribution is the quantitative logarithmic gap, its leading constant, and the formal proof.

The search covered the named sequences and their color components, maximal rook and bishop placements, Ferrers boards, intertwined partitions, maximal matchings, Stirling complexes, block permutations and dual symmetric inverse monoids. OpenAlex and DataCite led to the Ma–Zhang paper. A title and abstract screen of the 1,139 distinct records in the [Palomar math.CO index](https://data.palomar-registry.org/subjects/arxiv/math.CO.json) at retrieval found no keyword match for bishops or the target sequences. The index changes over time. It excludes other categories and is not a full-text search. Other terminology, unindexed papers, private results and inaccessible texts can defeat prior-art searches. No claim of worldwide priority is made.
