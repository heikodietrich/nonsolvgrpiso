#############################################################################
##
##  testall.g                                          nonsolvgrpiso package
##
##  Quick test of the package: all .tst files in this folder, that is, the
##  tests of PerfectId (perfectid.tst), of the isomorphism tests
##  (isom_in_P.tst), of hybrid groups (hybrid.tst), and the examples of the
##  manual (nonsolvgrpiso*.tst, extracted by makedoc.g).  For the full
##  regression test of PerfectId, call
##  PerfectId_DatabaseTest_small() (about 3 minutes) and
##  PerfectId_DatabaseTest_large() (about 15 minutes); further benchmarking
##  functions are in tst/benchmarks.g.
##
LoadPackage("nonsolvgrpiso");
TestDirectory(DirectoriesPackageLibrary("nonsolvgrpiso", "tst"),
  rec(exitGAP := true));
FORCE_QUIT_GAP(1);
