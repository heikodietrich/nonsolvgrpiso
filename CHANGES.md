# Changes in the NonsolvGrpIso package

## Version 1.5dev (unreleased)

* New: hybrid groups (Chapter 5 of the manual). A hybrid group represents a
  finite non-solvable group by a perfect permutation group, a solvable pc
  group, and the data that connects them. `HybridGroup` and `HybridGroupNC`
  construct hybrid groups from such data, and `IsomorphismHybridGroup`
  converts a non-solvable permutation group into a hybrid group. Further new
  functions are `HybridGroupEmbedding` and `HybridGroupSupplementInfo`.
* New test file `tst/hybrid.tst`.

## Version 1.4 (22/12/2026)

* Packaging changes only, following the conventions of the packages in the
  gap-packages organisation: the data files are stored uncompressed in the
  git repository and compressed only in the release archives, which are
  built with GitHub Actions; the generated manual is no longer kept in the
  repository; the bibliography and the README contain links (DOIs, URLs);
  the release archive is now called `NonsolvGrpIso-<version>.tar.gz`.
* The README and the manual explain that 61 of the groups of order 1966080
  need the file `perf33.grp` of the library of perfect groups, which is not
  distributed with GAP by default; the tests no longer need the file
  `perf27.grp` (groups of order 1376256) if it is not installed.

## Version 1.3 (14/12/2026)

* `PerfectId` for the order 1966080: the groups 1539 and 1541, and 1660
  and 1662, are now separated by a new invariant
  (`large_sylow2_quotient_aut_orders`, about 2.5 s per group in total)
  instead of `IsomorphismGroups`, which needed minutes to hours and more
  than 6 GB of memory. `IsomorphismGroups` is now used for 16 of the 7344
  groups (before: 20).

## Version 1.2 (13/12/2026)

* `PerfectId` for the order 1966080: `IsomorphismGroups` is now used for
  only 20 of the 7344 groups (before: 50). The maximal runtime for the
  other groups is now about 1 minute (before: 2 minutes).

## Version 1.1 (10/12/2026)

* `PerfectId` now also identifies the 7344 perfect groups of order
  1966080, with a separate decision tree.
  `PerfectIdRange()` now covers all orders below 2000000, that is, 15768
  groups of 453 orders.
* `PerfectId_DatabaseTest_large([1966080])` tests this order; it is not
  tested by default.
* The package now requires GAP 4.16.1 or later and the package tomlib.

## Version 1.0.2 (08/12/2026)

* `PerfectId` now also identifies the perfect groups of the orders 983040
  and 1376256 (1880 and 1639 groups), with separate decision trees.
  `PerfectIdRange()` now covers all orders below 2000000 except for
  1966080, that is, 8424 groups of 452 orders.
* `PerfectId_DatabaseTest_large()` now also tests these two orders.

## Version 1.0.1 (07/12/2026)

* `PerfectId` now also identifies the perfect groups of the four orders
  245760, 344064, 491520 and 688128 (582, 291, 1004 and 508 groups).
  `PerfectIdRange()` now covers all orders below 2000000 except for
  983040, 1376256 and 1966080, that is, 4905 groups of 450 orders.
* `PerfectId_DatabaseTest` has been replaced by two functions:
  `PerfectId_DatabaseTest_small()` tests all covered orders except the four
  new ones, and `PerfectId_DatabaseTest_large()` tests the four new orders,
  which have many perfect groups.
* The package ANUPQ is now required (it was suggested before).

## Version 1.0.0 (02/12/2026)

* First release.
