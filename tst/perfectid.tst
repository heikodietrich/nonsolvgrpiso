gap> START_TEST("perfectid.tst");
gap> orders := PerfectIdRange();;
gap> Length(orders);
453
gap> Sum(orders, NrPerfectGroups);
15768
gap> orders = SizesPerfectGroups();
true

# PerfectId tests whether the group is perfect if this is not yet known
gap> G := Group(GeneratorsOfGroup(PerfectGroup(7680, 3)));;
gap> HasIsPerfectGroup(G);
false
gap> PerfectId(G);
[ 7680, 3 ]
gap> HasIsPerfectGroup(G) and HasPerfectIdentification(G);
true
gap> G := Group(GeneratorsOfGroup(PerfectGroup(7680, 4)));;
gap> r := PerfectId(G, rec(return_record := true));;
gap> [r.status, r.identifier];
[ "identified", [ 7680, 4 ] ]

# groups that are not perfect, orders that are not covered
gap> G := SymmetricGroup(5);; IsPerfectGroup(G);; PerfectId(G);
fail
gap> PerfectId(SymmetricGroup(6), rec(return_record := true)).status;
"not_perfect"
gap> PerfectId(PSL(2, 128), rec(IsPerfect := true, return_record := true)).status;
"order_not_covered"

# orders with a single perfect group need no invariants
gap> PerfectId(AlternatingGroup(5), rec(IsPerfect := true, return_record := true)).stages;
[  ]

# PerfectIdentification uses PerfectId on catalogue orders
gap> PerfectIdentification(Group(GeneratorsOfGroup(PerfectGroup(61440, 17))));
[ 61440, 17 ]

# random conjugates of some catalogue groups
gap> Conj := function(n, k)
>   local P, g, G;
>   P := PerfectGroup(n, k);
>   g := Random(SymmetricGroup(LargestMovedPoint(P)));
>   G := Group(List(GeneratorsOfGroup(P), x -> x^g));
>   SetIsPerfectGroup(G, true);
>   return G;
> end;;
gap> ForAll([[960,1], [960,2], [15360,4], [30720,20], [43008,11], [86016,40],
>            [122880,12], [122880,257]], x -> PerfectId(Conj(x[1], x[2])) = x);
true
gap> ForAll([1..NrPerfectGroups(21504)], k -> PerfectId(Conj(21504, k)) = [21504, k]);
true

# the orders 245760, 344064, 491520 and 688128 (separate trees)
gap> ForAll([[245760,1], [245760,516], [344064,100], [344064,260],
>            [491520,688], [491520,695], [688128,282], [688128,508]],
>           x -> PerfectId(Conj(x[1], x[2])) = x);
true
gap> PerfectIdentification(Group(GeneratorsOfGroup(PerfectGroup(491520, 5))));
[ 491520, 5 ]

# the orders 983040 and 1376256 (separate trees); the library groups of
# order 1376256 are in the file perf27.grp, which is not distributed with
# GAP and PerfGrp by default
gap> ForAll([[983040,1], [983040,668], [983040,1188], [983040,1880]],
>           x -> PerfectId(Conj(x[1], x[2])) = x);
true
gap> perf27 := Filename(Concatenation(DirectoriesLibrary("grp"),
>                DirectoriesPackageLibrary("perfgrp", "data")), "perf27.grp") <> fail;;
gap> not perf27 or ForAll([[1376256,1], [1376256,13], [1376256,1639]],
>                         x -> PerfectId(Conj(x[1], x[2])) = x);
true

# orders above 245760
gap> ForAll([[262080,1], [262080,2], [311040,7], [787320,9], [787320,10],
>            [1105920,33], [1105920,47]], x -> PerfectId(Conj(x[1], x[2])) = x);
true
gap> ForAll([1..4], k -> PerfectId(Conj(1788864, k)) = [1788864, k]);
true
gap> G := Group(GeneratorsOfGroup(PerfectGroup(1980000, 1)));;
gap> PerfectId(G, rec(IsPerfect := true, return_record := true)).stages;
[  ]

# the package defines no other global names starting with PerfectId
# (PerfectIdentification is GAP's attribute)
gap> Set(Filtered(NamesGVars(), x -> StartsWith(x, "PerfectId") and IsBoundGlobal(x)));
[ "PerfectId", "PerfectIdRange", "PerfectId_DatabaseTest_large", 
  "PerfectId_DatabaseTest_small", "PerfectIdentification" ]
gap> STOP_TEST("perfectid.tst");
