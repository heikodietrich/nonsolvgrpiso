#############################################################################
##
##  invariants.gi                                      nonsolvgrpiso package
##
##  The isomorphism invariants used in the decision trees.
##
##  Every entry of the record nsgi_Invariants is a function G -> value, where
##  G is a finite group and the value is a GAP object built from integers,
##  booleans, strings, fail and lists of these.  The value must not depend on
##  the chosen representation of G: two isomorphic groups give equal values
##  (with respect to GAP's =).  This is the only property the decision trees
##  rely on.  Most values are therefore wrapped in Collected or sorted.
##
##  The names of the record components are the stage names stored in the
##  decision trees in gap/perfectid/trees_data.g.  Do not rename an entry
##  without rebuilding the trees.
##
#############################################################################


#############################################################################
##
##  Helper functions
##

##  The sorted list of pairs [element order, class size] of all conjugacy
##  classes of G: largest classes first, ties broken by increasing element
##  order.
BindGlobal("nsgi_ClassProfile", function(G)
  local pairs;
  pairs := List(ConjugacyClasses(G), c -> [Order(Representative(c)), Size(c)]);
  Sort(pairs, function(x, y)
    if x[2] <> y[2] then
      return x[2] > y[2];
    fi;
    return x[1] < y[1];
  end);
  return pairs;
end);

##  The conjugacy classes of involutions of G.
BindGlobal("nsgi_InvolutionClasses", G ->
  Filtered(ConjugacyClasses(G), c -> Order(Representative(c)) = 2));

##  A Sylow 2-subgroup of G as a pc group.  SylowSubgroup and
##  IsomorphismPcGroup store their results, so repeated calls are cheap.
BindGlobal("nsgi_Sylow2Pc", G ->
  Image(IsomorphismPcGroup(SylowSubgroup(G, 2))));

##  The same group, re-created from its pc code.  This gives a fresh pc
##  presentation, on which AutomorphismGroup (autpgrp) and
##  CharacteristicSubgroups (CRISP) perform better in the hard cases.
BindGlobal("nsgi_Sylow2PcRecoded", function(G)
  local S;
  S := nsgi_Sylow2Pc(G);
  return PcGroupCode(CodePcGroup(S), Size(S));
end);

##  For a 2-group S with automorphism group A and a subgroup H of S, return
##  the preimages in H of all A-invariant subspaces of H/Phi(H).  This is
##  only meaningful when H is A-invariant, which is the case for the terms of
##  the Frattini series of S.
BindGlobal("nsgi_FrattiniInvariantLayer", function(S, H, A)
  local N, Q, qpc, h, pre, mats, V, good, W, basis, gens;
  if Size(H) = 1 then
    return [];
  fi;
  N := FrattiniSubgroup(H);
  Q := FactorGroup(H, N);
  qpc := Pcgs(Q);
  if Length(qpc) = 0 then
    return [H];
  fi;
  h := NaturalHomomorphismByNormalSubgroup(H, N);
  pre := List(qpc, x -> PreImagesRepresentative(h, x));
  mats := List(GeneratorsOfGroup(A), a ->
    List(pre, x -> ExponentsOfPcElement(qpc, Image(h, Image(a, x)))));
  V := FullRowSpace(GF(2), Length(qpc));
  good := [];
  for W in AsList(Subspaces(V)) do
    basis := BasisVectors(Basis(W));
    if ForAll(mats, M -> ForAll(basis, v ->
         not IsBool(SolutionMat(basis, v * M)))) then
      gens := List(basis, v ->
        Product([1 .. Length(qpc)], i -> qpc[i]^IntFFE(v[i])));
      Add(good, PreImage(h, Subgroup(Q, gens)));
    fi;
  od;
  return good;
end);

##  The multiset of the class sizes of the elements of order e of G, where e
##  is a power of the prime p.  Every such element is conjugate to an element
##  of a Sylow p-subgroup S, so the classes of S are fused under G; this
##  avoids computing all conjugacy classes of G.
BindGlobal("nsgi_SylowPrimePowerClassSizes", function(G, p, e)
  local reps, x, n;
  reps := [];   # pairs [ |C_G(x)|, x ], one for every class of G
  for x in List(ConjugacyClasses(SylowSubgroup(G, p)), Representative) do
    if Order(x) = e then
      n := Size(Centralizer(G, x));
      if not ForAny(reps, r -> r[1] = n and IsConjugate(G, r[2], x)) then
        Add(reps, [n, x]);
      fi;
    fi;
  od;
  return Collected(List(reps, r -> Size(G) / r[1]));
end);

##  For the classes of maximal subgroups M of order m with abelian
##  invariants ab: the multiset of element orders of the conjugacy classes of
##  a Sylow 2-subgroup of M.
BindGlobal("nsgi_MaxSubSylow2OrderClassCounts", function(G, m, ab)
  return Collected(List(Filtered(MaximalSubgroupClassReps(G), M ->
    Size(M) = m and AbelianInvariants(M) = ab), M ->
      Collected(List(ConjugacyClasses(
        Image(IsomorphismPcGroup(SylowSubgroup(M, 2)))), c ->
          Order(Representative(c))))));
end);


#############################################################################
##
##  The invariants
##

BindGlobal("nsgi_Invariants", rec());

##  [ |Z(G)|, IdGroup(Z(G)) ]  (the second entry is fail if IdGroup is not
##  available for groups of order |Z(G)|).
nsgi_Invariants.centre := function(G)
  local z, id;
  z := Centre(G);
  id := fail;
  if IdGroupsAvailable(Size(z)) then
    id := IdGroup(z);
  fi;
  return [Size(z), id];
end;

##  Element orders and sizes of all conjugacy classes, see nsgi_ClassProfile.
nsgi_Invariants.class_profile := nsgi_ClassProfile;

##  For every conjugacy class x^G: the order and class size of x^e for
##  e in [1,-1,2,3,5,7]; sorted.  If e is coprime to |x|, then x^e generates
##  the same cyclic group as x and has the same centraliser, so only the
##  powers with gcd(e,|x|) > 1 need a centraliser computation.
nsgi_Invariants.power_maps := function(G)
  local rows, c, x, n, row, e, y;
  rows := [];
  for c in ConjugacyClasses(G) do
    x := Representative(c);
    n := Order(x);
    row := [[n, Size(c)]];
    for e in [-1, 2, 3, 5, 7] do
      if GcdInt(e, n) = 1 then
        Add(row, [n, Size(c)]);
      else
        y := x^e;
        if IsOne(y) then
          Add(row, [1, 1]);
        else
          Add(row, [Order(y), Size(ConjugacyClass(G, y))]);
        fi;
      fi;
    od;
    Add(rows, row);
  od;
  Sort(rows);
  return rows;
end;

##  The class sizes of the involutions (a part of class_profile, computed
##  from a Sylow 2-subgroup, see nsgi_SylowPrimePowerClassSizes).
nsgi_Invariants.involution_class_sizes := G ->
  nsgi_SylowPrimePowerClassSizes(G, 2, 2);

##  The class sizes of the elements of order 4 and of order 9.
nsgi_Invariants.order4_order9_class_sizes := G ->
  [nsgi_SylowPrimePowerClassSizes(G, 2, 4),
   nsgi_SylowPrimePowerClassSizes(G, 3, 9)];

##  The class sizes of the elements x of order 4 with x^2 in Z(G).
nsgi_Invariants.order4_square_central_class_sizes := function(G)
  local Z;
  Z := Centre(G);
  return Collected(List(Filtered(ConjugacyClasses(G), c ->
    Order(Representative(c)) = 4 and Representative(c)^2 in Z), Size));
end;

##  For the classes x^G of elements of order 4: [ |x^G|, |(x^2)^G| ], sorted.
nsgi_Invariants.order4_square_class_profile := function(G)
  local rows, c, x;
  rows := [];
  for c in ConjugacyClasses(G) do
    x := Representative(c);
    if Order(x) = 4 then
      Add(rows, [Size(c), Size(ConjugacyClass(G, x^2))]);
    fi;
  od;
  Sort(rows);
  return rows;
end;

##  |Aut(S)| for a Sylow 2-subgroup S of G.
nsgi_Invariants.aut_sylow2 := G -> Size(AutomorphismGroup(nsgi_Sylow2Pc(G)));

##  The multiset of degrees of the irreducible characters.
nsgi_Invariants.character_degree_profile := G ->
  Collected(List(Irr(G), chi -> chi[1]));

##  For every irreducible character chi: the multiset of pairs
##  [psi(1), <chi^2, psi>] over the constituents psi of chi^2.
nsgi_Invariants.irr_tensor_square_profile := function(G)
  local irr;
  irr := Irr(G);
  return Collected(List(irr, function(chi)
    local sq, m;
    sq := chi * chi;
    m := List(irr, psi -> ScalarProduct(sq, psi));
    return Collected(List(Filtered([1 .. Length(irr)], i -> m[i] <> 0),
                          i -> [irr[i][1], m[i]]));
  end));
end;

##  For every class of involutions u: [ |C|, Exp(C'/Z(C')) ] with C = C_G(u).
nsgi_Invariants.derived_involution_centralizers := function(G)
  return Collected(List(nsgi_InvolutionClasses(G), function(c)
    local C, D;
    C := Centralizer(G, Representative(c));
    D := DerivedSubgroup(C);
    return [Size(C), Exponent(FactorGroup(D, Centre(D)))];
  end));
end;

##  For every class of involutions u: [ |u^G|, abelian invariants of C_G(u) ].
nsgi_Invariants.involution_centralizer_abelian_profile := G ->
  Collected(List(nsgi_InvolutionClasses(G), c ->
    [Size(c), AbelianInvariants(Centralizer(G, Representative(c)))]));

##  For every class of involutions u: [ |C|, abelian invariants of Z(C) ]
##  with C = C_G(u).
nsgi_Invariants.involution_centralizer_centres := function(G)
  return Collected(List(nsgi_InvolutionClasses(G), function(c)
    local C;
    C := Centralizer(G, Representative(c));
    return [Size(C), AbelianInvariants(Centre(C))];
  end));
end;

##  For every class of involutions u: [ |u^G|, number of normal subgroups of
##  G containing u ].
nsgi_Invariants.involution_normal_membership := function(G)
  local ns;
  ns := NormalSubgroups(G);
  return Collected(List(nsgi_InvolutionClasses(G), c ->
    [Size(c), Number(ns, N -> Representative(c) in N)]));
end;

##  Indices of the subgroups returned by LowLayerSubgroups(G, 3).
nsgi_Invariants.low_layer_subgroups_3 := G ->
  Collected(List(LowLayerSubgroups(G, 3), H -> Index(G, H)));

##  For the classes of maximal subgroups M: [ |M|, number of classes of M ].
nsgi_Invariants.maximal_subgroup_profile := G ->
  Collected(List(MaximalSubgroupClassReps(G), M ->
    [Size(M), NrConjugacyClasses(M)]));

##  For the classes of maximal subgroups M: [ |M|, abelian invariants of M ].
nsgi_Invariants.maximal_subgroup_abelian_profile := G ->
  Collected(List(MaximalSubgroupClassReps(G), M ->
    [Size(M), AbelianInvariants(M)]));

##  For the classes of maximal subgroups M: the multiset of pairs
##  [element order, class size] of a Sylow 2-subgroup of M.
nsgi_Invariants.maximal_subgroup_sylow2_class_profile := G ->
  Collected(List(MaximalSubgroupClassReps(G), M ->
    Collected(List(ConjugacyClasses(
      Image(IsomorphismPcGroup(SylowSubgroup(M, 2)))), d ->
        [Order(Representative(d)), Size(d)]))));

##  Element orders of the classes of a Sylow 2-subgroup, only for the
##  maximal subgroups of one order and abelian invariants (see
##  nsgi_MaxSubSylow2OrderClassCounts).  These are much cheaper than
##  maximal_subgroup_sylow2_class_profile and separate the groups of order
##  122880 named in the component names.
nsgi_Invariants.maxsub_sylow2_order_counts_122880_119_120 := G ->
  nsgi_MaxSubSylow2OrderClassCounts(G, 24576, [3]);
nsgi_Invariants.maxsub_sylow2_order_counts_122880_152_155 := G ->
  nsgi_MaxSubSylow2OrderClassCounts(G, 7680, [2, 2]);
nsgi_Invariants.maxsub_sylow2_order_counts_122880_168_170 := G ->
  nsgi_MaxSubSylow2OrderClassCounts(G, 7680, [2, 2]);
nsgi_Invariants.maxsub_sylow2_order_counts_122880_184_185 := G ->
  nsgi_MaxSubSylow2OrderClassCounts(G, 7680, [4]);

##  For the abelian normal subgroups N: [ |N|, abelian invariants of N ].
nsgi_Invariants.normal_abelian_subgroup_profile := G ->
  Collected(List(Filtered(NormalSubgroups(G), IsAbelian), N ->
    [Size(N), AbelianInvariants(N)]));

##  The orders of all normal subgroups.
nsgi_Invariants.normal_subgroup_order_profile := G ->
  Collected(List(NormalSubgroups(G), Size));

##  For the normal subgroups N of order 16: the number of classes of G/N.
nsgi_Invariants.normal_order16_quotient_classes := G ->
  Collected(List(Filtered(NormalSubgroups(G), N -> Size(N) = 16), N ->
    NrConjugacyClasses(FactorGroup(G, N))));

##  IdGroup of the normaliser of a Sylow 5-subgroup.
nsgi_Invariants.normaliser_sylow5 := G ->
  IdGroup(Normalizer(G, SylowSubgroup(G, 5)));

##  The class profiles of G/N for the characteristic subgroups 1 < N of
##  Z(G): first [ "Z", |Z(G)|, class profile of G/Z(G) ], followed by the
##  sorted list of the entries [ "N", |N|, class profile of G/N ].
##  (A characteristic subgroup of Z(G) is characteristic in G.)
nsgi_Invariants.central_quotient_class_profiles := function(G)
  local Z, rest;
  Z := Centre(G);
  rest := List(Filtered(CharacteristicSubgroups(Z), N -> Size(N) > 1), N ->
    ["N", Size(N), nsgi_ClassProfile(FactorGroup(G, N))]);
  return Concatenation(
    [["Z", Size(Z), nsgi_ClassProfile(FactorGroup(G, Z))]], SortedList(rest));
end;

##  For N = Z(G) and every characteristic subgroup 1 < N of Z(G): |N|, the
##  class profile of Q = G/N and, recursively, the class profiles of Q/M for
##  the characteristic subgroups 1 < M < Q of Z(Q).  Entries are sorted, so
##  the value does not depend on the order in which subgroups are enumerated.
nsgi_Invariants.recursive_quotient_classes := function(G)
  local byString, Z, ans, N, Q, entry, sub;
  byString := function(a, b) return String(a) < String(b); end;
  Z := Centre(G);
  ans := [];
  for N in Set(Concatenation(
             Filtered(CharacteristicSubgroups(Z), N -> Size(N) > 1), [Z])) do
    Q := FactorGroup(G, N);
    entry := [Size(N), nsgi_ClassProfile(Q)];
    sub := List(Filtered(CharacteristicSubgroups(Centre(Q)), M -> Size(M) > 1),
                M -> [Size(M), nsgi_ClassProfile(FactorGroup(Q, M))]);
    Sort(sub, byString);
    Append(entry, sub);
    Add(ans, entry);
  od;
  Sort(ans, byString);
  return ans;
end;

##  |[Soc(G), G]|.
nsgi_Invariants.socle_commutator := G ->
  Size(CommutatorSubgroup(Socle(G), G));

##  The number of characteristic subgroups of a Sylow 2-subgroup.
nsgi_Invariants.sylow2_characteristic_subgroup_count := G ->
  Length(CharacteristicSubgroups(nsgi_Sylow2PcRecoded(G)));

##  For the conjugacy classes x^S of a Sylow 2-subgroup S:
##  [ |x|, |x^S|, abelian invariants of C_S(x) ].
nsgi_Invariants.sylow2_class_centralizer_profile := G ->
  Collected(List(ConjugacyClasses(nsgi_Sylow2Pc(G)), c ->
    [Order(Representative(c)), Size(c), AbelianInvariants(Centralizer(c))]));

##  For a Sylow 2-subgroup S: the class sizes of the conjugacy classes x^S
##  of elements of order 2 and of order 4 (a part of
##  sylow2_class_centralizer_profile without the centralisers).
nsgi_Invariants.sylow2_class_size_profile_orders_2_4 := function(G)
  local cl;
  cl := ConjugacyClasses(nsgi_Sylow2Pc(G));
  return List([2, 4], e ->
    Collected(List(Filtered(cl, c -> Order(Representative(c)) = e), Size)));
end;

##  The exponent of a Sylow 2-subgroup.
nsgi_Invariants.sylow2_exponent := G -> Exponent(nsgi_Sylow2Pc(G));

##  The orders and abelian invariants of the terms of the Frattini series
##  of a Sylow 2-subgroup (ending with [1, []]).
nsgi_Invariants.sylow2_frattini_profile := function(G)
  local H, ans;
  H := nsgi_Sylow2Pc(G);
  ans := [];
  while Size(H) > 1 do
    Add(ans, [Size(H), AbelianInvariants(H)]);
    H := FrattiniSubgroup(H);
  od;
  Add(ans, [1, []]);
  return ans;
end;

##  The set of pairs [ |X|, abelian invariants of X ], where X runs through
##  the first three terms H of the Frattini series of a Sylow 2-subgroup S
##  and the preimages in H of the Aut(S)-invariant subspaces of H/Phi(H).
nsgi_Invariants.frattini_layers := function(G)
  local S, A, H, d, records, key, X;
  S := nsgi_Sylow2PcRecoded(G);
  A := AutomorphismGroup(S);
  H := S;
  d := 0;
  records := [];
  while d <= 2 and Size(H) > 1 do
    for X in Concatenation([H], nsgi_FrattiniInvariantLayer(S, H, A)) do
      key := [Size(X), AbelianInvariants(X)];
      if not key in records then
        Add(records, key);
      fi;
    od;
    H := FrattiniSubgroup(H);
    d := d + 1;
  od;
  return SortedList(records);
end;

##  The abelian invariants of the maximal subgroups of a Sylow 2-subgroup.
nsgi_Invariants.sylow2_maximal_abelian_profile := G ->
  Collected(List(MaximalSubgroups(nsgi_Sylow2Pc(G)), AbelianInvariants));

##  For x running through representatives of the classes of elements of
##  order 8 of a Sylow 2-subgroup S and y through the involutions in C_S(x):
##  the multiset of indices |S : N_S(<x,y>)|.
nsgi_Invariants.sylow2_order8_centralizer_normalizer_indices := function(G)
  local S, reps;
  S := nsgi_Sylow2Pc(G);
  reps := List(Filtered(ConjugacyClasses(S), c -> Order(Representative(c)) = 8),
               Representative);
  return Collected(Concatenation(List(reps, x ->
    List(Filtered(Elements(Centralizer(S, x)), y -> Order(y) = 2), y ->
      Index(S, Normalizer(S, Subgroup(S, [x, y])))))));
end;

##  The same indices, but only for one element x of order 8 with
##  AbelianInvariants(C_S(x)) = [2,4,8], and y running through the
##  involutions in C_S(x).  This is only used to separate the groups 3 and 4
##  of order 122880.  For each of these two groups, all 12 classes of such
##  elements x give the same value, so the value does not depend on which
##  class is taken, and it is an isomorphism invariant for these groups.
nsgi_Invariants.sylow2_order8_centralizer_2_4_8_normalizer_indices_122880_3_4 :=
function(G)
  local S, cl, x, C, values, d, idx;
  S := nsgi_Sylow2Pc(G);
  cl := First(ConjugacyClasses(S), c -> Order(Representative(c)) = 8 and
              AbelianInvariants(Centralizer(c)) = [2, 4, 8]);
  if cl = fail then
    return fail;
  fi;
  x := Representative(cl);
  C := Centralizer(S, x);
  values := [];
  for d in ConjugacyClasses(C) do
    if Order(Representative(d)) = 2 then
      idx := Index(S, Normalizer(S, Subgroup(S, [x, Representative(d)])));
      Append(values, ListWithIdenticalEntries(Size(d), idx));
    fi;
  od;
  return Collected(values);
end;

##  CodePcGroup of the standard presentation of a Sylow 2-subgroup, computed
##  with EpimorphismStandardPresentation of the ANUPQ package.  Two 2-groups
##  are isomorphic if and only if their standard presentations are equal.
##  Returns fail if ANUPQ is not loaded or its pq program fails (for many
##  Sylow 2-subgroups of order 2^13 it stops with an integer overflow), so
##  the tree nodes using this invariant have a fallback subtree.  The pq
##  program runs as a separate process, so its time is not part of Runtime().
nsgi_Invariants.sylow2_standard_code := function(G)
  local S, info, levels, silent, breaks, result, ni, i;
  if not IsPackageLoaded("anupq") then
    return fail;
  fi;
  S := nsgi_Sylow2Pc(G);
  # pq errors are expected: catch them without messages or a break loop
  info := [ValueGlobal("InfoANUPQ"), InfoWarning];
  levels := List(info, InfoLevel);
  silent := SilentNonInteractiveErrors;
  breaks := BreakOnError;
  for i in [1, 2] do
    SetInfoLevel(info[i], 0);
  od;
  SilentNonInteractiveErrors := true;
  BreakOnError := false;
  result := CALL_WITH_CATCH(function()
    local epi, Q;
    epi := ValueGlobal("EpimorphismStandardPresentation")(S : Prime := 2);
    Q := PcGroupFpGroup(Range(epi));
    if Size(Q) <> Size(S) then
      return fail;
    fi;
    return CodePcGroup(Q);
  end, []);
  if result[1] <> true then
    # make sure that the pq process of the failed call has ended
    ni := ValueGlobal("ANUPQData");
    if IsBound(ni.ni) and IsBound(ni.ni.stream) then
      CALL_WITH_CATCH(CloseStream, [ni.ni.stream]);
    fi;
  fi;
  BreakOnError := breaks;
  SilentNonInteractiveErrors := silent;
  for i in [1, 2] do
    SetInfoLevel(info[i], levels[i]);
  od;
  if result[1] = true and Length(result) = 2 then
    return result[2];
  fi;
  return fail;
end;


#############################################################################
##
##  nsgi_Invariant( <G>, <name> )
##
##  Evaluate the invariant called <name> on <G>.
##
BindGlobal("nsgi_Invariant", function(G, name)
  if not IsBound(nsgi_Invariants.(name)) then
    Error("PerfectId: unknown invariant \"", name, "\"");
  fi;
  return nsgi_Invariants.(name)(G);
end);
