gap> START_TEST("perfectid.tst");
gap> orders := PerfectIdRange();;
gap> Length(orders);
178
gap> Sum(orders, NrPerfectGroups);
1065
gap> orders = Filtered([1..245759], n -> NrPerfectGroups(n) > 0);
true

# PerfectId needs to know that the group is perfect
gap> G := Group(GeneratorsOfGroup(PerfectGroup(7680, 3)));;
gap> PerfectId(G);
Error, PerfectId: GAP does not know whether G is perfect; call IsPerfectGroup(\
G) first
gap> IsPerfectGroup(G);
true
gap> PerfectId(G);
[ 7680, 3 ]
gap> HasPerfectIdentification(G);
true

# groups that are not perfect, orders that are not covered
gap> G := SymmetricGroup(5);; IsPerfectGroup(G);; PerfectId(G);
fail
gap> G := Group(GeneratorsOfGroup(PerfectGroup(245760, 1)));;
gap> PerfectId(G, rec(IsPerfect := true, return_record := true)).status;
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

# the package defines no other global names starting with PerfectId
# (PerfectIdentification is GAP's attribute)
gap> Set(Filtered(NamesGVars(), x -> StartsWith(x, "PerfectId") and IsBoundGlobal(x)));
[ "PerfectId", "PerfectIdRange", "PerfectId_DatabaseTest", 
  "PerfectIdentification" ]
gap> STOP_TEST("perfectid.tst");
