# TODO

* `gap/isom_in_P/perfect_db.gi` has no entries yet for the perfect groups of
  the orders 245760, 344064, 491520, 688128, 983040 and 1376256, which were
  added to `PerfectIdRange()` in versions 1.0.1 and 1.0.2. The entries `[n, k,
  |Z(P)|, |Out(P)|, nr]` are needed for all 582 + 291 + 1004 + 508 + 1880 +
  1639 = 5904 groups
  `P = PerfectGroup(n,k)` of these orders. Until they are added, the
  isomorphism tests cannot decide whether a perfect residuum of one of these
  orders lies in the class 𝒫: if both perfect residua are identified as the
  same group of one of these orders, `IsIsomorphicNonsolvableGroups_inP`
  returns `fail` and `IsomorphismNonsolvableGroups_inP` uses its slow
  fallback branch. When the entries are added, also remove the exception for
  these orders in `tst/isom_in_P.tst` and in the comments of
  `gap/isom_in_P/perfect_db.gi`, `gap/isom_in_P/nonsolviso_in_P.gi` and
  `gap/isom_in_P/nonsolviso_in_P.gd`.
