# TODO

* `gap/isom_in_P/perfect_db.gi` has no entries yet for the perfect groups of
  the orders 245760, 344064, 491520, 688128, 983040, 1376256 and 1966080,
  which were added to `PerfectIdRange()` in versions 1.0.1, 1.0.2 and
  1.1. The entries `[n, k, |Z(P)|, |Out(P)|, nr]` are needed for all
  582 + 291 + 1004 + 508 + 1880 + 1639 + 7344 = 13248 groups
  `P = PerfectGroup(n,k)` of these orders. Until they are added, the
  isomorphism tests cannot decide whether a perfect residuum of one of these
  orders lies in the class 𝒫: if both perfect residua are identified as the
  same group of one of these orders, `IsIsomorphicNonsolvableGroups_inP`
  returns `fail` and `IsomorphismNonsolvableGroups_inP` uses its slow
  fallback branch. When the entries are added, also remove the exception for
  these orders in `tst/isom_in_P.tst` and in the comments of
  `gap/isom_in_P/perfect_db.gi`, `gap/isom_in_P/nonsolviso_in_P.gi` and
  `gap/isom_in_P/nonsolviso_in_P.gd`.

* `PerfectId` for the order 1966080: the invariants in the tree do not
  separate 16 of the 7344 groups, which form 8 blocks: {2727, 2728},
  {2730, 2732}, {2805, 2806}, {2866, 2867}, {2882, 2883}, {2920, 2921},
  {5644, 5647}, {5713, 5716} (see
  `nsgi_LargeIsomorphismBlocks` in `gap/perfectid/perfectid_large.gi`;
  45 further groups are decided by isomorphism tests of their Sylow
  2-subgroups, see `nsgi_LargeSylow2IsomorphismBlocks`; the blocks
  {1539, 1541} and {1660, 1662} are separated by the invariant
  `large_sylow2_quotient_aut_orders` since version 1.3). For the 8
  blocks, `PatheticIsomorphism` on the Sylow 2-subgroups as pc groups is
  either too slow or stops with "Collector not large enough" (autpgrp calls
  `PQuotient(F, p, 1)`, whose collector has 256 generators).
  For these, the last node of the tree tests isomorphism with each group
  of the block with `IsomorphismGroups` (in both directions) and returns
  `k` only for a checked isomorphism, otherwise `fail`. This is correct
  but can be very slow (more than 2 hours for copies of the groups 1662
  and 1673). Canonical invariants separating these groups are still
  needed. For these 8 blocks the Sylow 2-subgroups are not known to be
  non-isomorphic (Magma runs out of memory; GAP's `IsomorphismGroups` on the
  Sylow 2-subgroups returns `fail` across 7 of the blocks, which is not a
  proof). Invariants tried without success (version 1.3): the analogue of
  `large_sylow2_quotient_aut_orders` (here Z(S) ∩ γ₄(S) = 1), the orders
  |Aut(S/N)| for N ≤ Z(S) and for quotients by Z(S) ∩ γᵢ(S) and
  Z₂(S) ∩ γᵢ(S), and colour refinement on the lattice of characteristic
  subgroups of S. For {2730, 2732}, `AGSRMatchedCharacteristics` (GAP
  library) returns `fail` for the Sylow 2-subgroups but succeeds on random
  copies, which may point to a usable invariant. Note: `IsomorphismGroups(G, P)` returned `fail` for a conjugate
  `G` of `P = PerfectGroup(1966080, 5644)`, while `IsomorphismGroups(P, G)`
  found an isomorphism; hence the result `fail` of `IsomorphismGroups` is
  not used to exclude a candidate.
