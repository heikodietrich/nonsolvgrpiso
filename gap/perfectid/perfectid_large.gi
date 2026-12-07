#############################################################################
##
##  perfectid_large.gi                                 nonsolvgrpiso package
##
##  Decision trees for the seven orders below 2*10^6 that are not covered by
##  the trees in gap/perfectid/trees_data.g:
##
##    245760 = 2^14.3.5,  344064 = 2^14.3.7,  491520 = 2^15.3.5,
##    688128 = 2^15.3.7,  983040 = 2^16.3.5, 1376256 = 2^16.3.7,
##    1966080 = 2^17.3.5.
##
##  This file is independent of the trees for the other orders: it has its
##  own data file gap/perfectid/trees_large_data.g, its own cache and its
##  own identification function nsgi_IdentifyLarge.  It uses the invariants
##  in nsgi_Invariants (gap/perfectid/invariants.gi), the tree walk
##  nsgi_WalkTree and the conversion nsgi_PermGroup (gap/perfectid/trees.gi),
##  and adds new invariants to nsgi_Invariants under names that start with
##  "large_"; the existing entries of nsgi_Invariants are not changed.
##  PerfectId (gap/perfectid/perfectid.gi) calls nsgi_IdentifyLarge for the
##  orders in nsgi_LargeCoveredOrders(), currently 245760, 344064, 491520
##  and 688128; these orders are included in PerfectIdRange().  Note that
##  nsgi_IsCatalogueOrder is still true only for the orders of the other
##  trees: some invariants below use it to decide which quotients they
##  identify, so it must not change.
##
##  The trees have the format described in gap/perfectid/trees.gi.  Many
##  groups of these orders are separated only by their Sylow 2-subgroups,
##  so the trees use sylow2_standard_code (ANUPQ) more often than the other
##  trees; as there, a node using it has a fallback subtree without it, if
##  the other invariants separate the groups below that node.
##
##  Unlike nsgi_BuildTree, which evaluates the invariants while it builds a
##  tree, the trees here are built from precomputed values and runtimes of
##  the invariants (see nsgi_LargeBuildTree), because evaluating all
##  candidate invariants on all groups of these orders takes hours.
##
#############################################################################

##  The orders handled in this file.
BindGlobal("nsgi_LargeOrders",
  [245760, 344064, 491520, 688128, 983040, 1376256, 1966080]);

##  Session cache: the list of tree records (fail until the data file has
##  been read).
BindGlobal("nsgi_LargeCache", rec(trees := fail));

##  The file containing the trees.
BindGlobal("nsgi_LargeTreeFile", function()
  return Concatenation(Filename(DirectoriesPackageLibrary("nonsolvgrpiso",
                                  "gap/perfectid")[1], ""),
                       "trees_large_data.g");
end);

##  The list of all tree records, sorted by order (read on first use; the
##  empty list if the data file does not exist yet).
BindGlobal("nsgi_LargeTrees", function()
  local file;
  if nsgi_LargeCache.trees = fail then
    file := nsgi_LargeTreeFile();
    if IsExistingFile(file) then
      nsgi_LargeCache.trees := ReadAsFunction(file)();
    else
      nsgi_LargeCache.trees := [];
    fi;
  fi;
  return nsgi_LargeCache.trees;
end);

##  The tree record for order n, or fail.
BindGlobal("nsgi_LargeTree", n -> First(nsgi_LargeTrees(), t -> t.order = n));

##  The orders in nsgi_LargeOrders for which a tree exists.
BindGlobal("nsgi_LargeCoveredOrders", function()
  return Filtered(nsgi_LargeOrders, n -> nsgi_LargeTree(n) <> fail);
end);

##  Whether n is one of the orders handled by nsgi_IdentifyLarge.  (The
##  tree file is only read if n is in nsgi_LargeOrders.)
BindGlobal("nsgi_IsLargeCoveredOrder", n ->
  n in nsgi_LargeOrders and nsgi_LargeTree(n) <> fail);


#############################################################################
##
##  New invariants
##

##  nsgi_LargePGroupCode( <P> )
##
##  CodePcGroup of the standard presentation of the 2-group <P>, computed
##  with EpimorphismStandardPresentation of ANUPQ (the standard presentation
##  depends only on the isomorphism type of <P>), or fail if ANUPQ is not
##  available or pq fails.  The errors of pq are caught as in the invariant
##  sylow2_standard_code (see there).
BindGlobal("nsgi_LargePGroupCode", function(P)
  local info, levels, silent, breaks, result, ni, i;
  if not IsPackageLoaded("anupq") or not IsBoundGlobal("CALL_WITH_CATCH")
     or not IsBoundGlobal("EpimorphismStandardPresentation") then
    return fail;
  fi;
  P := PcGroupWithPcgs(PcgsPCentralSeriesPGroup(P));
  info := [ValueGlobal("InfoANUPQ"), InfoWarning];
  levels := List(info, InfoLevel);
  silent := SilentNonInteractiveErrors;
  breaks := BreakOnError;
  for i in [1, 2] do
    SetInfoLevel(info[i], 0);
  od;
  SilentNonInteractiveErrors := true;
  BreakOnError := false;
  result := ValueGlobal("CALL_WITH_CATCH")(function()
    local epi, Q;
    epi := ValueGlobal("EpimorphismStandardPresentation")(P : Prime := 2);
    Q := PcGroupFpGroup(Range(epi));
    if Size(Q) <> Size(P) then
      return fail;
    fi;
    return CodePcGroup(Q);
  end, []);
  if result[1] <> true and IsBoundGlobal("ANUPQData") then
    ni := ValueGlobal("ANUPQData");
    if IsRecord(ni) and IsBound(ni.ni) and IsBound(ni.ni.stream) then
      ValueGlobal("CALL_WITH_CATCH")(CloseStream, [ni.ni.stream]);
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
end);

##  Let S be a Sylow 2-subgroup with |S/Phi(S)| <= 32, and let X be the set
##  of maximal subgroups of S of minimal rank.  The value is the multiset of
##  [ orbit length, standard presentation code of a representative ] over
##  the orbits of Aut(S) (computed with AutPGrp) on X; fail if pq fails.
##  For some Sylow subgroups pq is slow on S itself (rank 4) but fast on its
##  maximal subgroups of rank 3, and the codes of these still differ for
##  non-isomorphic S (for example for 245760 #27 and #28).
nsgi_Invariants.large_sylow2_maximal_codes := function(G)
  local S, F, h, Q, maxs, rk, r0, A, auts, orbs, seen, res, i, j, orb,
        new, a, M, pos, code;
  S := nsgi_Sylow2Pc(G);
  F := FrattiniSubgroup(S);
  if Size(S) / Size(F) > 32 then
    return fail;
  fi;
  h := NaturalHomomorphismByNormalSubgroup(S, F);
  Q := Image(h);
  maxs := List(Filtered(AllSubgroups(Q), U -> Index(Q, U) = 2),
               U -> PreImage(h, U));
  rk := List(maxs, M -> LogInt(Index(M, FrattiniSubgroup(M)), 2));
  r0 := Minimum(rk);
  maxs := maxs{Filtered([1 .. Length(maxs)], i -> rk[i] = r0)};
  A := AutomorphismGroup(S);
  auts := GeneratorsOfGroup(A);
  seen := List(maxs, M -> false);
  res := [];
  for i in [1 .. Length(maxs)] do
    if not seen[i] then
      seen[i] := true;
      orb := [i];
      for j in orb do
        for a in auts do
          M := Image(a, maxs[j]);
          pos := PositionProperty(maxs, X -> X = M);
          if not seen[pos] then
            seen[pos] := true;
            Add(orb, pos);
          fi;
        od;
      od;
      code := nsgi_LargePGroupCode(maxs[i]);
      if code = fail then
        return fail;
      fi;
      Add(res, [Length(orb), code]);
    fi;
  od;
  return Collected(res);
end;

##  Let S be a Sylow 2-subgroup, L = N_G(S) and T a Sylow 3-subgroup of L;
##  the pair (S, T) is unique up to conjugacy.  For a generator t of T, let
##  X be the set of subgroups <a, a^t> of S with a of order 4 and
##  a a^t a^(t^2) = 1.  Replacing t by t^-1 replaces a by a^-1 and gives
##  the same subgroups, so X does not depend on t.  The value is the multiset
##  of [ |H|, |N_L(H)| ] for H in X, computed in a pc group isomorphic to L.
##  (Only for groups with a Sylow 3-subgroup of order 3.)
nsgi_Invariants.large_sylow2_t_orbit_subgroups := function(G)
  local S, L, iso, P, Sp, t, Hs, a, b, H;
  S := SylowSubgroup(G, 2);
  L := Normalizer(G, S);
  if Size(L) mod 9 = 0 or Size(L) mod 3 <> 0 or not IsSolvableGroup(L) then
    return fail;
  fi;
  iso := IsomorphismPcGroup(L);
  P := Image(iso);
  Sp := Image(iso, S);
  t := Image(iso, GeneratorsOfGroup(SylowSubgroup(L, 3))[1]);
  Hs := [];
  for a in Sp do
    if Order(a) = 4 then
      b := a^t;
      if IsOne(a * b * b^t) then
        H := Subgroup(P, [a, b]);
        if not H in Hs then
          Add(Hs, H);
        fi;
      fi;
    fi;
  od;
  return Collected(List(Hs, H -> [Size(H), Size(Normalizer(P, H))]));
end;

##  Let Omega_1(Z(G)) = <z> have order 2, and S a Sylow 2-subgroup with
##  |S/Phi(S)| <= 32 (otherwise fail; z lies in S).  For the subgroups M > Phi(S) of S: the
##  multiset of [ |S:M|, abelian invariants of M, |M'|, whether z lies in
##  M', Phi(M), Agemo_1(M), [M', M], |Z(M)| ].  The pair (S, z) is unique up
##  to conjugacy, so this is an isomorphism invariant.  It sees which
##  central extension of G/<z> by <z> the group G is, which invariants of S
##  alone do not.
nsgi_Invariants.large_sylow2_central_involution_subgroups := function(G)
  local Z, Sg, iso, S, z, F, h, Q, res, U, M, D;
  Z := Centre(G);
  if Size(Z) = 1 or not IsPGroup(Z) or Size(Omega(Z, 2)) <> 2 then
    return fail;
  fi;
  Z := Omega(Z, 2);
  if Size(Z) <> 2 then
    return fail;
  fi;
  Sg := SylowSubgroup(G, 2);
  iso := IsomorphismPcGroup(Sg);
  S := Image(iso);
  z := Image(iso, GeneratorsOfGroup(Z)[1]);
  F := FrattiniSubgroup(S);
  if Size(S) / Size(F) > 32 then
    return fail;
  fi;
  h := NaturalHomomorphismByNormalSubgroup(S, F);
  Q := Image(h);
  res := [];
  for U in AllSubgroups(Q) do
    if Size(U) > 1 then
      M := PreImage(h, U);
      D := DerivedSubgroup(M);
      Add(res, [Index(S, M), AbelianInvariants(M), Size(D), z in D,
                z in FrattiniSubgroup(M), z in Agemo(M, 2),
                z in CommutatorSubgroup(D, M), Size(Centre(M))]);
    fi;
  od;
  return Collected(res);
end;

##  Let Omega_1(Z(G)) = <z> have order 2 (otherwise fail).  For the
##  conjugacy classes x^G: the multiset of [ |x|, |x^G|, |C|, |C'|, and
##  whether z lies in C', C'', [C', C], Phi(C), the perfect residuum of C ],
##  where C = C_G(x).
nsgi_Invariants.large_central_involution_centralizers := function(G)
  local Z, z;
  Z := Centre(G);
  if Size(Z) = 1 or not IsPGroup(Z) or Size(Omega(Z, 2)) <> 2 then
    return fail;
  fi;
  z := GeneratorsOfGroup(Omega(Z, 2))[1];
  return Collected(List(ConjugacyClasses(G), function(c)
    local X, D;
    X := Centralizer(c);
    D := DerivedSubgroup(X);
    return [Order(Representative(c)), Size(c), Size(X), Size(D), z in D,
            z in DerivedSubgroup(D), z in CommutatorSubgroup(D, X),
            z in FrattiniSubgroup(X), z in PerfectResiduum(X)];
  end));
end;

##  For every subgroup Y of order 2 of Z(G), the multiset over the
##  non-solvable maximal subgroups M (up to conjugacy) of [ |M|, the
##  multiset of [ element order, class size ] of the classes of T/Y ], for a
##  Sylow 2-subgroup T of M (note Y <= Z(G) <= Phi(G) <= M, and Y <= T);
##  the value is the multiset of these multisets over Y.
nsgi_Invariants.large_maximal_sylow_central_quotients := function(G)
  local Z, Ys, data, M, T, iso, res, Y, r, d, TY;
  Z := Centre(G);
  Ys := List(Filtered(Elements(Z), z -> Order(z) = 2), z -> Group(z));
  data := [];
  for M in MaximalSubgroupClassReps(G) do
    if not IsSolvableGroup(M) then
      T := SylowSubgroup(M, 2);
      Add(data, [Size(M), IsomorphismPcGroup(T)]);
    fi;
  od;
  res := [];
  for Y in Ys do
    r := [];
    for d in data do
      TY := Image(NaturalHomomorphismByNormalSubgroupNC(Image(d[2]),
                                                        Image(d[2], Y)));
      Add(r, [d[1], Collected(List(ConjugacyClasses(TY), c ->
                       [Order(Representative(c)), Size(c)]))]);
    od;
    Add(res, Collected(r));
  od;
  return Collected(res);
end;

##  Let R = O_2(G), K = Omega_1(Z(R')) (characteristic) and Q = G/K, as a
##  permutation group on the cosets of K P for a Sylow 5-subgroup P (the
##  kernel of this action is the core of K P, which contains K; it equals K
##  if |Q| = |G/K|, which is checked, otherwise the natural homomorphism is
##  used; similarly for Q/Y).  The value is [ |K|, PerfectId(Q), the multiset over the
##  central subgroups Y of order 2 of Q of [ abelian invariants of the
##  preimage of Y in G, PerfectId(Q/Y) ] ]; fail if a quotient order is not
##  covered by PerfectId.
nsgi_Invariants.large_radical_derived_quotient_ids := function(G)
  local R, K, P5, hom, Q, P5Q, res, z, Y, q;
  R := DerivedSubgroup(PCore(G, 2));
  if Size(R) = 1 then
    return fail;
  fi;
  K := Omega(Centre(R), 2);
  if Size(K) = 1 or not nsgi_IsCatalogueOrder(Size(G) / Size(K))
     or not nsgi_IsCatalogueOrder(Size(G) / Size(K) / 2) then
    return fail;
  fi;
  P5 := SylowSubgroup(G, 5);
  hom := FactorCosetAction(G, ClosureGroup(K, P5));
  if Size(Image(hom)) <> Size(G) / Size(K) then
    hom := NaturalHomomorphismByNormalSubgroup(G, K);
  fi;
  Q := Image(hom);
  P5Q := Image(hom, P5);
  res := [];
  for z in Filtered(Elements(Centre(Q)), z -> Order(z) = 2) do
    Y := Group(z);
    q := Image(FactorCosetAction(Q, ClosureGroup(Y, P5Q)));
    if Size(q) <> Size(Q) / 2 then
      q := Image(NaturalHomomorphismByNormalSubgroup(Q, Y));
    fi;
    Add(res, [AbelianInvariants(PreImages(hom, Y)),
              PerfectId(q, rec(IsPerfect := true))]);
  od;
  return [Size(K), PerfectId(Q, rec(IsPerfect := true)), Collected(res)];
end;

##  For the conjugacy classes x^S of a Sylow 2-subgroup S:
##  [ |x|, |x^S|, |(x^2)^S|, abelian invariants of C_S(x), |C_S(x)'| ].
nsgi_Invariants.large_sylow2_power_class_profile := function(G)
  local S;
  S := nsgi_Sylow2Pc(G);
  return Collected(List(ConjugacyClasses(S), function(c)
    local x, C;
    x := Representative(c);
    C := Centralizer(c);
    return [Order(x), Size(c), Size(ConjugacyClass(S, x^2)),
            AbelianInvariants(C), Size(DerivedSubgroup(C))];
  end));
end;

##  For every class of involutions u, with C = C_G(u) and D = C':
##  [ |u^G|, abelian invariants of C, |D|, abelian invariants of Z(D) and
##  of D ].  (A cheaper relative of derived_involution_centralizers.)
nsgi_Invariants.large_involution_centralizer_derived := G ->
  Collected(List(nsgi_InvolutionClasses(G), function(c)
    local C, D;
    C := Centralizer(G, Representative(c));
    D := DerivedSubgroup(C);
    return [Size(c), AbelianInvariants(C), Size(D),
            AbelianInvariants(Centre(D)), AbelianInvariants(D)];
  end));

##  For every class of involutions u: [ |u^G|, the multiset of pairs
##  (element order, class size) of the conjugacy classes of C_G(u) ].
nsgi_Invariants.large_involution_centralizer_classes := G ->
  Collected(List(nsgi_InvolutionClasses(G), c ->
    [Size(c), nsgi_PcClassProfile(Centralizer(G, Representative(c)))]));

##  For the classes of non-solvable maximal subgroups M (these supplement
##  the solvable radical, since the maximal subgroups of the simple
##  quotients A5 and L3(2) are solvable), with O = O_2(M):
##  [ |M|, abelian invariants of M, |M'|, abelian invariants of Z(M), of O
##  and of Z(O), |Phi(O)|, and for the conjugacy classes x^T of a Sylow
##  2-subgroup T of M the multiset of [ |x|, |x^T|, abelian invariants of
##  C_T(x) ] ].
nsgi_Invariants.large_nonsolvable_maximal_profile := G ->
  Collected(List(Filtered(MaximalSubgroupClassReps(G), M ->
                   not IsSolvableGroup(M)), function(M)
    local O, T;
    O := PCore(M, 2);
    T := Image(IsomorphismPcGroup(SylowSubgroup(M, 2)));
    return [Size(M), AbelianInvariants(M), Size(DerivedSubgroup(M)),
            AbelianInvariants(Centre(M)), AbelianInvariants(O),
            AbelianInvariants(Centre(O)), Size(FrattiniSubgroup(O)),
            Collected(List(ConjugacyClasses(T), c ->
              [Order(Representative(c)), Size(c),
               AbelianInvariants(Centralizer(c))]))];
  end));

##  A cheaper variant of large_nonsolvable_maximal_profile: for the classes
##  of non-solvable maximal subgroups M, with O = O_2(M) and a Sylow
##  2-subgroup T of M, [ |M|, abelian invariants of M, |M'|, abelian
##  invariants of Z(M), of O and of Z(O), |Phi(O)|, the multiset of
##  [ |x|, |x^T| ] over the classes x^T of T ].  Let R = O_2(G).  If
##  MR = G, then O = M meet R (as M meet R is a normal 2-subgroup of M and
##  M/(M meet R) is isomorphic to G/R, which has no non-trivial normal
##  2-subgroup); if moreover G/R is simple (A5 or L3(2) here), then Z(M)
##  lies in O, so Z(M) is the centralizer of M in Z(O).  These are computed
##  in a pc group for O; otherwise PCore and Centre are used.
nsgi_Invariants.large_nonsolvable_maximal_profile_fast := function(G)
  local R, simple;
  R := PCore(G, 2);
  simple := Size(G) / Size(R) in [60, 168];
  return Collected(List(Filtered(MaximalSubgroupClassReps(G), M ->
                   not IsSolvableGroup(M)), function(M)
    local O, iso, Op, ZO, ZM, T, supp;
    O := Intersection(M, R);
    supp := Size(M) * Size(R) / Size(O) = Size(G);
    if not supp then
      O := PCore(M, 2);
    fi;
    iso := IsomorphismPcGroup(O);
    Op := Image(iso);
    ZO := Centre(Op);
    if supp and simple then
      ZM := Intersection(List(GeneratorsOfGroup(M), m ->
                         Centralizer(PreImage(iso, ZO), m)));
    else
      ZM := Centre(M);
    fi;
    T := Image(IsomorphismPcGroup(SylowSubgroup(M, 2)));
    return [Size(M), AbelianInvariants(M), Size(DerivedSubgroup(M)),
            AbelianInvariants(ZM), AbelianInvariants(Op),
            AbelianInvariants(ZO), Size(FrattiniSubgroup(Op)),
            Collected(List(ConjugacyClasses(T), c ->
              [Order(Representative(c)), Size(c)]))];
  end));
end;

##  For the subgroups Y of order 2 of Z(G) and a Sylow 2-subgroup S: the
##  multiset of the class profiles (multisets of [ element order, class
##  size ]) of S/Y.
nsgi_Invariants.large_sylow2_central_quotient_classes := function(G)
  local Z, iso, P;
  Z := Centre(G);
  iso := IsomorphismPcGroup(SylowSubgroup(G, 2));
  P := Image(iso);
  return Collected(List(Filtered(Elements(Z), z -> Order(z) = 2), function(z)
    local Q;
    Q := Image(NaturalHomomorphismByNormalSubgroupNC(P,
                 Subgroup(P, [Image(iso, z)])));
    return Collected(List(ConjugacyClasses(Q), c ->
                       [Order(Representative(c)), Size(c)]));
  end));
end;

##  For a Sylow 2-subgroup S and the elements z of order 2 of Z(S): the
##  multiset of [ whether z lies in S', in Phi(S), |Z(S/<z>)|, abelian
##  invariants and exponent of S/<z>, the multiset of [ element order,
##  class size ] of S/<z> ].
nsgi_Invariants.large_sylow2_centre_quotient_profiles := function(G)
  local S, D, F;
  S := nsgi_Sylow2Pc(G);
  D := DerivedSubgroup(S);
  F := FrattiniSubgroup(S);
  return Collected(List(Filtered(Elements(Omega(Centre(S), 2)), z ->
                                 Order(z) = 2), function(z)
    local Q;
    Q := Image(NaturalHomomorphismByNormalSubgroupNC(S, Subgroup(S, [z])));
    return [z in D, z in F, Size(Centre(Q)), AbelianInvariants(Q),
            Exponent(Q), Collected(List(ConjugacyClasses(Q), c ->
                           [Order(Representative(c)), Size(c)]))];
  end));
end;

##  The multiset of |Aut(S/Y)| (AutPGrp, on a fresh pc presentation) for a
##  Sylow 2-subgroup S and the subgroups Y = <z> of order 2 of Z = Z(G) with
##  z in Agemo_1(Z) (an Aut(Z)-invariant set), together with their number.
nsgi_Invariants.large_sylow2_central_quotient_auts_squares := function(G)
  local Z, A, iso, P, Ys;
  Z := Centre(G);
  if Size(Z) = 1 or not IsPGroup(Z) then
    return fail;
  fi;
  A := Agemo(Z, 2);
  iso := IsomorphismPcGroup(SylowSubgroup(G, 2));
  P := Image(iso);
  Ys := List(Filtered(Elements(A), z -> Order(z) = 2), z -> Group(z));
  return [Length(Ys), Collected(List(Ys, function(Y)
    local Q;
    Q := Image(NaturalHomomorphismByNormalSubgroupNC(P, Image(iso, Y)));
    return Size(AutomorphismGroup(PcGroupCode(CodePcGroup(Q), Size(Q))));
  end))];
end;

##  Cheaper variants of large_maximal_sylow_central_quotients: only the
##  non-solvable maximal subgroups M of smallest order are used, and only
##  the subgroups Y = <z> of order 2 of Z = Z(G) with z in Agemo_1(Z)
##  ("squares") or with z not in Agemo_1(Z) ("nonsquares"); both sets of
##  subgroups are invariant under Aut(Z).  The value is [ number of Y,
##  number of M, the multiset over Y of the multiset over M of [ |M|, the
##  multiset of [ element order, class size ] of T/Y ] ], for a Sylow
##  2-subgroup T of M.
BindGlobal("nsgi_LargeMaximalSylowCentralQuotients", function(G, squares)
  local Z, A, Ys, Ms, m, data, res, Y, r, d, TY;
  Z := Centre(G);
  if Size(Z) = 1 or not IsPGroup(Z) then
    return fail;
  fi;
  A := Agemo(Z, 2);
  Ys := List(Filtered(Elements(Z), z -> Order(z) = 2 and
                                        (z in A) = squares), z -> Group(z));
  Ms := Filtered(MaximalSubgroupClassReps(G), M -> not IsSolvableGroup(M));
  if Ms = [] then
    return fail;
  fi;
  m := Minimum(List(Ms, Size));
  Ms := Filtered(Ms, M -> Size(M) = m);
  data := List(Ms, M -> IsomorphismPcGroup(SylowSubgroup(M, 2)));
  res := [];
  for Y in Ys do
    r := [];
    for d in data do
      TY := Image(NaturalHomomorphismByNormalSubgroupNC(Image(d),
                                                        Image(d, Y)));
      Add(r, Collected(List(ConjugacyClasses(TY), c ->
                         [Order(Representative(c)), Size(c)])));
    od;
    Add(res, Collected(r));
  od;
  return [Length(Ys), Length(Ms), m, Collected(res)];
end);

nsgi_Invariants.large_maximal_sylow_central_quotients_squares := G ->
  nsgi_LargeMaximalSylowCentralQuotients(G, true);

nsgi_Invariants.large_maximal_sylow_central_quotients_nonsquares := G ->
  nsgi_LargeMaximalSylowCentralQuotients(G, false);

##  Class profiles of the central quotients G/Y for subgroups Y of Z = Z(G).
##
##  Every subgroup Y of Z is normal in G, so the multiset of the class
##  profiles of G/Y, over a set of subgroups Y that is invariant under
##  Aut(Z), is an isomorphism invariant.  These profiles are computed from
##  the small group Q = G/Z only: for a class q^Q with a preimage x in G and
##  the preimage H of C_Q(q), the map H -> Z, h -> x^-1 x^h, is a
##  homomorphism, whose image St(q) consists of the z in Z with xz ~ x.
##  With w(q) = x^|q| in Z, the elements of G/Y above q^Q form one class
##  for every coset zSt(q)Y of St(q)Y in Z; it has |q^Q| |St(q)Y| / |Y|
##  elements of order |q| times the order of w(q) z^|q| in Z/Y.
##
##  nsgi_LargeCentralExtensionData( <G> ) returns [ Z, list of the
##  quadruples [ |q|, |q^Q|, St(q), w(q) ] ];
##  nsgi_LargeCentralQuotientProfile( <Z>, <data>, <Y> ) returns the
##  multiset of pairs [ element order, class size ] of G/Y.
BindGlobal("nsgi_LargeCentralExtensionData", function(G)
  local Z, h, Q, data, c, q, x, H;
  Z := Centre(G);
  h := NaturalHomomorphismByNormalSubgroup(G, Z);
  Q := Image(h);
  data := [];
  for c in ConjugacyClasses(Q) do
    q := Representative(c);
    x := PreImagesRepresentative(h, q);
    H := PreImage(h, Centralizer(c));
    Add(data, [Order(q), Size(c),
               Subgroup(Z, List(GeneratorsOfGroup(H), g -> x^-1 * x^g)),
               x^Order(q)]);
  od;
  return [Z, data];
end);

BindGlobal("nsgi_LargeCentralQuotientProfile", function(Z, data, Y)
  local profile, r, SY, z, w;
  profile := [];
  for r in data do
    SY := ClosureGroup(r[3], Y);
    for z in RightTransversal(Z, SY) do
      w := r[4] * z^r[1];
      Add(profile, [r[1] * First([1 .. Exponent(Z)], e -> w^e in Y),
                    r[2] * Size(SY) / Size(Y)]);
    od;
  od;
  return Collected(profile);
end);

##  The multiset of [ |Y|, abelian invariants of Y, class profile of G/Y ]
##  for the subgroups Y of Z(G) of order at most 2 or index at most 2
##  (including 1 and Z(G)); the empty list if Z(G) = 1.
nsgi_Invariants.large_central_extension_profile := function(G)
  local d;
  if Size(Centre(G)) = 1 then
    return [];
  fi;
  d := nsgi_LargeCentralExtensionData(G);
  return Collected(List(Filtered(AllSubgroups(d[1]), Y ->
                          Size(Y) <= 2 or Index(d[1], Y) <= 2), Y ->
    [Size(Y), AbelianInvariants(Y),
     nsgi_LargeCentralQuotientProfile(d[1], d[2], Y)]));
end;

##  The same for all subgroups Y of Z(G).
nsgi_Invariants.large_central_extension_profile_all := function(G)
  local d;
  if Size(Centre(G)) = 1 then
    return [];
  fi;
  d := nsgi_LargeCentralExtensionData(G);
  return Collected(List(AllSubgroups(d[1]), Y ->
    [Size(Y), AbelianInvariants(Y),
     nsgi_LargeCentralQuotientProfile(d[1], d[2], Y)]));
end;

##  The signature of the chain of non-solvable subgroups: for H, the list
##  [ |H|, abelian invariants of H and of Z(H), the sorted signatures (one
##  level lower) of the classes of non-solvable maximal subgroups of H ],
##  for two levels below G.
BindGlobal("nsgi_LargeSupplementSignature", function(H, depth)
  local sig;
  sig := function(H, depth)
    local s;
    s := [Size(H), AbelianInvariants(H), AbelianInvariants(Centre(H))];
    if depth > 0 then
      Add(s, SortedList(List(Filtered(MaximalSubgroupClassReps(H), M ->
                               not IsSolvableGroup(M)), M ->
        sig(M, depth - 1))));
    fi;
    return s;
  end;
  return sig(H, depth);
end);

nsgi_Invariants.large_supplement_signature := G ->
  nsgi_LargeSupplementSignature(G, 2);


#############################################################################
##
##  Central quotients identified recursively
##
##  Every subgroup Y of Z = Z(G) is normal in G, and G/Y is again perfect.
##  If |G/Y| is in PerfectIdRange(), then G/Y is identified with the trees
##  for the smaller orders (PerfectId).  The multiset of these identifiers,
##  over an Aut(Z)-invariant set of subgroups Y, is an isomorphism invariant.
##

##  The order of the largest proper central quotient that PerfectId
##  identifies: the largest n/|Y| in PerfectIdRange() for 1 < |Y| dividing
##  |Z(G)|, or fail.
BindGlobal("nsgi_LargeCentralQuotientOrder", function(G)
  local z, ds;
  z := Size(Centre(G));
  ds := Filtered(DivisorsInt(z), d -> d > 1 and
                 nsgi_IsCatalogueOrder(Size(G) / d));
  if ds = [] then
    return fail;
  fi;
  return Size(G) / Minimum(ds);
end);

##  For the characteristic subgroups 1 < Y of Z(G) with |G/Y| in
##  PerfectIdRange(): the sorted list of [ |Y|, abelian invariants of Y,
##  PerfectId(G/Y) ].
nsgi_Invariants.large_characteristic_central_quotient_ids := G ->
  SortedList(List(Filtered(CharacteristicSubgroups(Centre(G)), Y ->
                    Size(Y) > 1 and nsgi_IsCatalogueOrder(Size(G) / Size(Y))),
    Y -> [Size(Y), AbelianInvariants(Y),
          PerfectId(Image(NaturalHomomorphismByNormalSubgroup(G, Y)),
                    rec(IsPerfect := true))]));

##  For all subgroups Y of Z(G) such that |G/Y| is the order
##  nsgi_LargeCentralQuotientOrder(G): the multiset of [ abelian invariants
##  of Y, PerfectId(G/Y) ].  (Slow: one quotient for every Y.)
nsgi_Invariants.large_central_quotient_ids := function(G)
  local m;
  m := nsgi_LargeCentralQuotientOrder(G);
  if m = fail then
    return [];
  fi;
  return Collected(List(Filtered(AllSubgroups(Centre(G)), Y ->
                          Size(G) / Size(Y) = m), Y ->
    [AbelianInvariants(Y),
     PerfectId(Image(NaturalHomomorphismByNormalSubgroup(G, Y)),
               rec(IsPerfect := true))]));
end;

##  The quotients S/Y of a Sylow 2-subgroup S of G (as pc groups), for the
##  cyclic subgroups Y of Z(G) with |G/Y| = nsgi_LargeCentralQuotientOrder(G).
BindGlobal("nsgi_LargeSylowCentralQuotients", function(G)
  local m, S, iso, P;
  m := nsgi_LargeCentralQuotientOrder(G);
  if m = fail then
    return [];
  fi;
  S := SylowSubgroup(G, 2);
  iso := IsomorphismPcGroup(S);
  P := Image(iso);
  return List(Filtered(AllSubgroups(Centre(G)), Y ->
                Size(G) / Size(Y) = m and IsCyclic(Y)), Y ->
    Image(NaturalHomomorphismByNormalSubgroup(P, Image(iso, Y))));
end);

##  The multiset of |Aut(S/Y)| for the quotients S/Y of
##  nsgi_LargeSylowCentralQuotients (computed with autpgrp on a fresh pc
##  presentation).  This is the part of PerfectId(G/Y) that separates the
##  groups in question, without constructing G/Y.
nsgi_Invariants.large_sylow2_central_quotient_auts := G ->
  Collected(List(nsgi_LargeSylowCentralQuotients(G), Q ->
    Size(AutomorphismGroup(PcGroupCode(CodePcGroup(Q), Size(Q))))));

##  A cheaper refinement of large_sylow2_central_quotient_auts.  Let S be a
##  Sylow 2-subgroup of G (as a pc group), A = Aut(S) (shared with
##  aut_sylow2), and Ys the cyclic subgroups Y of Z(G) with
##  |G/Y| = nsgi_LargeCentralQuotientOrder(G).  The group A acts on the
##  cyclic subgroups of Z(S) of order |Y|; for every A-orbit O meeting Ys we
##  record [ |O|, |O meet Ys|, |Aut(S/Y)| for one Y in O meet Ys ].  As
##  S/Y and S/Y^a are isomorphic for a in A, the last entry does not depend
##  on the choice of Y; and as the Sylow 2-subgroups of G are conjugate, the
##  multiset of these triples is an isomorphism invariant of G.  This needs
##  one autpgrp computation per orbit instead of one per Y.
nsgi_Invariants.large_sylow2_central_quotient_auts_orbits := function(G)
  local m, S, iso, P, A, Ys, k, cyc, orbs, res, o, rep, Q;
  m := nsgi_LargeCentralQuotientOrder(G);
  if m = fail then
    return [];
  fi;
  S := SylowSubgroup(G, 2);
  iso := IsomorphismPcGroup(S);
  P := Image(iso);
  Ys := Filtered(AllSubgroups(Centre(G)), Y ->
                 Size(G) / Size(Y) = m and IsCyclic(Y));
  if Ys = [] then
    return [];
  fi;
  k := Size(Ys[1]);
  if not IsPrimePowerInt(k) or k mod 2 <> 0 then
    return fail;
  fi;
  ##  cyclic subgroups of order k, each given by its set of elements
  Ys := Set(Ys, Y -> AsSet(Image(iso, Y)));
  cyc := Set(Filtered(AsList(Centre(P)), x -> Order(x) = k),
             x -> AsSet(Group(x)));
  A := AutomorphismGroup(P);
  orbs := OrbitsDomain(A, cyc, OnSets);
  res := [];
  for o in orbs do
    rep := First(o, Y -> Y in Ys);
    if rep <> fail then
      Q := Image(NaturalHomomorphismByNormalSubgroup(P, Subgroup(P, rep)));
      Add(res, [Length(o), Number(o, Y -> Y in Ys),
                Size(AutomorphismGroup(PcGroupCode(CodePcGroup(Q),
                                                   Size(Q))))]);
    fi;
  od;
  return Collected(res);
end;

##  The multiset of |Aut(S/Y)| for a Sylow 2-subgroup S of G and the
##  subgroups Y of Z(G) of order 2 that are not contained in the subgroup
##  of squares of Z(G) (an Aut(Z(G))-invariant set of subgroups).
nsgi_Invariants.large_sylow2_central_quotient_auts_order2 := function(G)
  local Z, A, S, iso, P;
  Z := Centre(G);
  A := Agemo(Z, 2);
  S := SylowSubgroup(G, 2);
  iso := IsomorphismPcGroup(S);
  P := Image(iso);
  return Collected(List(Filtered(AllSubgroups(Z), Y ->
                          Size(Y) = 2 and not IsSubset(A, Y)), function(Y)
    local Q;
    Q := Image(NaturalHomomorphismByNormalSubgroup(P, Image(iso, Y)));
    return Size(AutomorphismGroup(PcGroupCode(CodePcGroup(Q), Size(Q))));
  end));
end;

##  For the same cyclic subgroups Y of Z(G): the multiset over Y of the
##  multisets over the classes of maximal subgroups M of G (all of which
##  contain Z(G), as G is perfect) of [ |M|, the multiset of element orders
##  of the conjugacy classes of T/Y ] for a Sylow 2-subgroup T of M.
nsgi_Invariants.large_maximal_central_quotient_profile := function(G)
  local m, Ys, Ms;
  m := nsgi_LargeCentralQuotientOrder(G);
  if m = fail then
    return [];
  fi;
  Ys := Filtered(AllSubgroups(Centre(G)), Y ->
          Size(G) / Size(Y) = m and IsCyclic(Y));
  Ms := List(MaximalSubgroupClassReps(G), M ->
          [Size(M), IsomorphismPcGroup(SylowSubgroup(M, 2))]);
  return Collected(List(Ys, Y -> Collected(List(Ms, M ->
    [M[1], Collected(List(ConjugacyClasses(Image(
       NaturalHomomorphismByNormalSubgroup(Image(M[2]), Image(M[2], Y)))),
       c -> Order(Representative(c))))]))));
end;


#############################################################################
##
##  Isomorphism tests as fallbacks for ANUPQ failures
##
##  The sets [k_1, ..., k_m] of groups of order n in
##  nsgi_LargeIsomorphismBlocks are separated in the trees only by
##  invariants using ANUPQ (large_sylow2_maximal_codes); no other invariant
##  has been found that separates them in reasonable time.  If ANUPQ fails,
##  the tree walk uses the fallback subtree, in which an isomorphism test
##  separates them.
##  For each such set there is an invariant large_isomorphism_n_k1_..._km,
##  which is only used in the tree node for exactly these groups: it returns
##  the first k_i (i < m) such that G is isomorphic to PerfectGroup(n,k_i),
##  and k_m otherwise.  Since G is isomorphic to exactly one of these
##  groups, this identifies G; but IsomorphismGroups takes about a minute.
##
BindGlobal("nsgi_LargeIsomorphismBlocks", [
  [245760, [27, 28]], [245760, [268, 269]] ]);

BindGlobal("nsgi_LargeIsomorphismStage", block ->
  Concatenation("large_isomorphism_", String(block[1]), "_",
                JoinStringsWithSeparator(List(block[2], String), "_")));

Perform(nsgi_LargeIsomorphismBlocks, function(block)
  nsgi_Invariants.(nsgi_LargeIsomorphismStage(block)) := function(G)
    local k;
    for k in block[2]{[1 .. Length(block[2]) - 1]} do
      if IsomorphismGroups(G, Group(GeneratorsOfGroup(
                                 PerfectGroup(block[1], k)))) <> fail then
        return k;
      fi;
    od;
    return block[2][Length(block[2])];
  end;
end);


#############################################################################
##
##  Identification
##

##  Identify the perfect group G of an order in nsgi_LargeCoveredOrders().
##  Returns a record as nsgi_Identify does.
BindGlobal("nsgi_IdentifyLarge", function(G)
  local t, n, stages, k, status;
  t := nsgi_Clock();
  n := Size(G);
  stages := [];
  if not n in nsgi_LargeCoveredOrders() then
    return rec(status := "order_not_covered", order := n, identifier := fail,
               stages := stages, runtime_ms := nsgi_Clock() - t);
  fi;
  G := nsgi_PermGroup(G);
  k := nsgi_WalkTree(G, nsgi_LargeTree(n).tree, stages);
  if k = fail then
    # Safety net: some invariants use randomised algorithms (for example
    # MaximalSubgroupClassReps).  In a database test, one walk out of
    # several thousand ended in a value not stored in the tree, which could
    # not be reproduced; so the walk is repeated once on a fresh copy of G.
    G := Group(GeneratorsOfGroup(G), One(G));
    k := nsgi_WalkTree(G, nsgi_LargeTree(n).tree, stages);
  fi;
  if k = fail then
    status := "no_match";
  else
    status := "identified";
    k := [n, k];
  fi;
  return rec(status := status, order := n, identifier := k,
             stages := stages, runtime_ms := nsgi_Clock() - t);
end);

##  The median of a non-empty list of numbers (the lower one for even
##  length).
BindGlobal("nsgi_LargeMedian", function(l)
  l := SortedList(l);
  return l[QuoInt(Length(l) + 1, 2)];
end);

#############################################################################
##
##  Building the trees from precomputed invariant values
##
##  A table of precomputed values is a list <data>, where data[k] (if bound)
##  is a record with the components
##
##    k       the catalogue number,
##    vals    a record: vals.(name) is the value of the invariant <name> on
##            PerfectGroup(n,k) (fail if it could not be computed),
##    times   a record: times.(name) is its runtime in ms.
##
##  An invariant can be used at a node only if its value is known and not
##  fail for all groups below that node.
##

##  nsgi_LargeBuildSubtree( <n>, <data>, <ids>, <stages>[, <options>] )
##
##  Build a decision tree for the groups PerfectGroup(n,k) with k in <ids>
##  from the table <data>, using the invariants in <stages>.  At every node,
##  the invariant is chosen that maximises the gain of information per
##  runtime: the decrease of the entropy of the partition of the remaining
##  candidates, divided by 1 plus the median runtime of the invariant on
##  these candidates (the maximal runtime if <options>.cost is "max"; this
##  favours a small worst case).  Invariants whose runtime on one of the
##  candidates exceeds <options>.max_time (default 1000 ms) are only used
##  if no other invariant splits the candidates.
##
##  Invariants in the list <options>.unsafe (default:
##  [ "sylow2_standard_code" ]) may return fail on other inputs (see
##  trees.gi); a node using one of them gets a fallback subtree built
##  without the unsafe invariants, if these separate the candidates.
##
##  A set of candidates that cannot be separated by the invariants gets an
##  isomorphism test node if it is listed in nsgi_LargeIsomorphismBlocks.
##  Raises an error listing all other sets of candidates that cannot be
##  separated.
BindGlobal("nsgi_LargeBuildSubtree", function(arg)
  local n, data, options, name, entropy, bad, choose, build, tree;
  n := arg[1];
  data := arg[2];
  options := rec(max_time := 1000, unsafe := ["sylow2_standard_code"],
                 cost := "median");
  if Length(arg) > 4 then
    for name in RecNames(arg[5]) do
      options.(name) := arg[5].(name);
    od;
  fi;
  bad := [];

  # sum of m*log(m) over the block sizes m (smaller is better)
  entropy := blocks -> Sum(blocks, b -> Length(b) * Log(Float(Length(b))));

  # the best invariant in stages for ids, as a record, or fail
  choose := function(ids, stages)
    local best, s, vals, distinct, blocks, times, score;
    best := fail;
    for s in stages do
      if ForAll(ids, k -> IsBound(data[k].vals.(s))) then
        vals := List(ids, k -> data[k].vals.(s));
        if not fail in vals then
          distinct := DuplicateFreeList(vals);
          if Length(distinct) > 1 then
            blocks := List(distinct, v -> ids{Positions(vals, v)});
            times := List(ids, k -> data[k].times.(s));
            if options.cost = "max" then
              score := (entropy([ids]) - entropy(blocks))
                       / (1 + Maximum(times));
            else
              score := (entropy([ids]) - entropy(blocks))
                       / (1 + nsgi_LargeMedian(times));
            fi;
            if best = fail or score > best.score then
              best := rec(stage := s, score := score, values := distinct,
                          blocks := blocks);
            fi;
          fi;
        fi;
      fi;
    od;
    return best;
  end;

  # the subtree for ids, or fail if the candidates cannot be separated (in
  # which case ids is recorded in bad if record is true)
  build := function(ids, stages, record)
    local fast, best, block, children, node;
    if Length(ids) = 1 then
      return ids[1];
    fi;
    fast := Filtered(stages, s -> ForAll(ids, k ->
              not IsBound(data[k].times.(s)) or
              data[k].times.(s) <= options.max_time));
    best := choose(ids, fast);
    if best = fail then
      best := choose(ids, stages);
    fi;
    if best = fail then
      block := First(nsgi_LargeIsomorphismBlocks, b ->
                     b[1] = n and Set(b[2]) = Set(ids));
      if block <> fail then
        return rec(stage := nsgi_LargeIsomorphismStage(block),
                   values := ShallowCopy(block[2]),
                   children := ShallowCopy(block[2]));
      fi;
      if record then
        Add(bad, ids);
      fi;
      return fail;
    fi;
    children := List(best.blocks, b ->
      build(b, Filtered(stages, s -> s <> best.stage), record));
    if fail in children then
      return fail;
    fi;
    node := rec(stage := best.stage, values := best.values,
                children := children);
    if best.stage in options.unsafe then
      children := build(ids, Difference(stages, options.unsafe), false);
      if children <> fail then
        node.fallback := children;
      fi;
    fi;
    return node;
  end;

  tree := build(arg[3], arg[4], true);
  if tree = fail then
    Error("nsgi_LargeBuildSubtree: these groups of order ", n,
          " cannot be separated: ", bad);
  fi;
  return tree;
end);

##  nsgi_LargeBuildTree( <n>, <data>, <stages>[, <options>] )
##
##  The tree record for all groups of order <n>, see nsgi_LargeBuildSubtree.
BindGlobal("nsgi_LargeBuildTree", function(arg)
  local n;
  n := arg[1];
  return rec(order := n, groups := NrPerfectGroups(n),
             tree := CallFuncList(nsgi_LargeBuildSubtree,
               Concatenation([n, arg[2], [1 .. NrPerfectGroups(n)]],
                             arg{[3 .. Length(arg)]})));
end);

##  nsgi_LargePathCosts( <tree>, <data> )
##
##  For every group k: [ k, the sum of the precomputed runtimes of the
##  invariants on the path from the root to the leaf k (not using fallback
##  subtrees) ], sorted by decreasing cost.  This overestimates the actual
##  runtime, since invariants share cached data (for example a Sylow
##  subgroup or the conjugacy classes).
BindGlobal("nsgi_LargePathCosts", function(tree, data)
  local res, k, node, cost;
  res := [];
  for k in Filtered([1 .. Length(data)], k -> IsBound(data[k])) do
    node := tree;
    cost := 0;
    while not IsInt(node) do
      if not IsBound(data[k].vals.(node.stage)) then
        # an isomorphism test node, see nsgi_LargeIsomorphismBlocks
        node := k;
        break;
      fi;
      cost := cost + data[k].times.(node.stage);
      node := node.children[Position(node.values,
                                     data[k].vals.(node.stage))];
    od;
    if node <> k then
      Error("nsgi_LargePathCosts: group ", k, " ends in leaf ", node);
    fi;
    Add(res, [k, cost]);
  od;
  return SortedList(res, function(a, b) return a[2] > b[2]; end);
end);

##  nsgi_LargeWriteTrees( <trees> )
##
##  Write the list <trees> of tree records, sorted by order, to the file
##  gap/perfectid/trees_large_data.g and use it in the current session.
BindGlobal("nsgi_LargeWriteTrees", function(trees)
  local file, t;
  trees := SortedList(trees, function(a, b) return a.order < b.order; end);
  file := nsgi_LargeTreeFile();
  PrintTo(file,
    "# PerfectId decision trees for the orders in nsgi_LargeOrders.\n",
    "# See gap/perfectid/perfectid_large.gi and gap/perfectid/trees.gi.\n",
    "return [\n");
  for t in trees do
    AppendTo(file, "\n# order ", t.order, "\n", t, ",\n");
  od;
  AppendTo(file, "\n];\n");
  nsgi_LargeCache.trees := trees;
end);

##  nsgi_LargeWriteTree( <tree> )
##
##  Add the tree record <tree>, replacing any tree for the same order.
BindGlobal("nsgi_LargeWriteTree", function(tree)
  nsgi_LargeWriteTrees(Concatenation(
    Filtered(nsgi_LargeTrees(), t -> t.order <> tree.order), [tree]));
end);
