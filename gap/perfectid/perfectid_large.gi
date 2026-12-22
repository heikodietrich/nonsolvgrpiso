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
##  own data files (gap/perfectid/trees_large_data.g for the first four
##  orders, one file for each other order; see nsgi_LargeTreeFiles), its
##  own cache and its own identification function nsgi_IdentifyLarge.  It
##  uses the invariants in nsgi_Invariants (gap/perfectid/invariants.gi),
##  the tree walk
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

##  The files containing the trees, with the orders whose trees they hold.
##  The files are stored uncompressed in the git repository; in the release
##  archives they are compressed with gzip, and GAP reads the compressed
##  file <file>.gz transparently if <file> does not exist (therefore the
##  existence of a file is tested with IsReadableFile, not IsExistingFile).
##  The orders 983040, 1376256 and 1966080, which have many
##  groups, have one file each, separate from the trees for the first four
##  orders: identifying a group of one order never reads the files of the
##  other orders, so their performance is not affected.  A file must hold trees for exactly the
##  orders listed with it; an order is covered (see nsgi_LargeCoveredOrders)
##  if it is listed here and its file exists, so deciding coverage never
##  reads a tree file.
BindGlobal("nsgi_LargeTreeFiles", [
  ["trees_large_data.g", [245760, 344064, 491520, 688128]],
  ["trees_983040_data.g", [983040]],
  ["trees_1376256_data.g", [1376256]],
  ["trees_1966080_data.g", [1966080]] ]);

##  Session cache: cache.files[i] is the list of tree records in the i-th
##  file of nsgi_LargeTreeFiles (unbound until that file has been read).
BindGlobal("nsgi_LargeCache", rec(files := []));

##  The position in nsgi_LargeTreeFiles of the file for order n, or fail.
BindGlobal("nsgi_LargeTreeFileIndex", n ->
  PositionProperty(nsgi_LargeTreeFiles, f -> n in f[2]));

##  The full path of the i-th file of nsgi_LargeTreeFiles.
BindGlobal("nsgi_LargeTreeFilePath", i ->
  Concatenation(Filename(DirectoriesPackageLibrary("nonsolvgrpiso",
                           "gap/perfectid")[1], ""),
                nsgi_LargeTreeFiles[i][1]));

##  The list of tree records in the i-th file of nsgi_LargeTreeFiles (read
##  on first use; the empty list if the file does not exist).
BindGlobal("nsgi_LargeFileTrees", function(i)
  local file;
  if not IsBound(nsgi_LargeCache.files[i]) then
    file := nsgi_LargeTreeFilePath(i);
    if IsReadableFile(file) then
      nsgi_LargeCache.files[i] := ReadAsFunction(file)();
    else
      nsgi_LargeCache.files[i] := [];
    fi;
  fi;
  return nsgi_LargeCache.files[i];
end);

##  The tree record for order n, or fail.  Only the file for n is read.
BindGlobal("nsgi_LargeTree", function(n)
  local i;
  i := nsgi_LargeTreeFileIndex(n);
  if i = fail then
    return fail;
  fi;
  return First(nsgi_LargeFileTrees(i), t -> t.order = n);
end);

##  The list of all tree records, sorted by order (reads all files; used
##  only for writing and testing the trees).
BindGlobal("nsgi_LargeTrees", function()
  return SortedList(Concatenation(List([1 .. Length(nsgi_LargeTreeFiles)],
                                       nsgi_LargeFileTrees)),
                    function(a, b) return a.order < b.order; end);
end);

##  The orders in nsgi_LargeOrders for which a tree exists (without reading
##  the tree files).
BindGlobal("nsgi_LargeCoveredOrders", function()
  return Filtered(nsgi_LargeOrders, n -> nsgi_LargeTreeFileIndex(n) <> fail
    and IsReadableFile(nsgi_LargeTreeFilePath(nsgi_LargeTreeFileIndex(n))));
end);

##  Whether n is one of the orders handled by nsgi_IdentifyLarge.
BindGlobal("nsgi_IsLargeCoveredOrder", n ->
  n in nsgi_LargeOrders and n in nsgi_LargeCoveredOrders());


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

##  The same value as large_sylow2_t_orbit_subgroups, computed faster: t is
##  a non-identity generator of T, the subgroups in X are collected as
##  sorted element lists, and the normaliser N_L(T) acts on X (it maps t to
##  t or t^-1, which define the same set X), with |N_L(H)| constant on its
##  orbits; so one normaliser is computed for each orbit, counted with the
##  orbit length.
nsgi_Invariants.large_sylow2_t_orbit_subgroups_fast := function(G)
  local S, L, iso, P, Sp, t, seen, a, b, res, o, H, NT;
  S := SylowSubgroup(G, 2);
  L := Normalizer(G, S);
  if Size(L) mod 9 = 0 or Size(L) mod 3 <> 0 or not IsSolvableGroup(L) then
    return fail;
  fi;
  iso := IsomorphismPcGroup(L);
  P := Image(iso);
  Sp := Image(iso, S);
  t := Image(iso, First(GeneratorsOfGroup(SylowSubgroup(L, 3)),
                        x -> not IsOne(x)));
  seen := [];
  for a in Sp do
    if Order(a) = 4 then
      b := a^t;
      if IsOne(a * b * b^t) then
        AddSet(seen, AsSSortedList(Subgroup(P, [a, b])));
      fi;
    fi;
  od;
  res := [];
  NT := Normalizer(P, Subgroup(P, [t]));
  for o in Orbits(NT, seen, OnSets) do
    H := Subgroup(P, o[1]);
    Append(res, ListWithIdenticalEntries(Length(o),
                                         [Size(H), Size(Normalizer(P, H))]));
  od;
  return Collected(res);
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

##  For an involution z in Z(G): an action homomorphism of G with kernel
##  <z> (so its image is G/<z>), or fail.  As
##  z is central, the pairs {x, x^z} form blocks; the kernel K of the action
##  on these blocks (and on the points fixed by z) consists of elements that
##  act on each orbit moved by z either trivially or as z.  Adding the
##  blocks {(a, b), (a, b)^z} on the G-orbit of a pair (a, b) from two such
##  orbits removes those elements of K that act differently on the two
##  orbits; a and b are chosen to keep these pair orbits small.
BindGlobal("nsgi_LargeCentralInvolutionQuotient", function(G, z)
  local orbs, mv, fix, dom, act, best, O1, a, Ga, bs, c, b, prs;
  orbs := Orbits(G, MovedPoints(G));
  mv := Filtered(orbs, O -> O[1] ^ z <> O[1]);
  fix := Concatenation(Filtered(orbs, O -> O[1] ^ z = O[1]));
  dom := Concatenation(Concatenation(List(mv, O ->
           Set(List(O, x -> Set([[x], [x ^ z]]))))), List(fix, x -> [[x]]));
  act := ActionHomomorphism(G, dom, OnSetsTuples);
  if Size(Image(act)) = Size(G) / 2 then
    return act;
  fi;
  best := fail;
  for O1 in mv do
    a := O1[1];
    Ga := Stabilizer(G, a);
    bs := List(Filtered(mv, O -> O <> O1), function(O)
      local os, m;
      os := Orbits(Ga, O);
      m := Minimum(List(os, Length));
      return [Length(O1) * m / 2, First(os, o -> Length(o) = m)[1]];
    end);
    SortBy(bs, x -> x[1]);
    c := Sum(bs, x -> x[1]);
    if best = fail or c < best[1] then
      best := [c, a, bs];
    fi;
  od;
  if best = fail then
    return fail;
  fi;
  a := best[2];
  for b in best[3] do
    prs := Orbit(G, [a, b[2]], OnTuples);
    Append(dom, Set(List(prs, t -> Set([t, OnTuples(t, z)]))));
    act := ActionHomomorphism(G, dom, OnSetsTuples);
    if Size(Image(act)) = Size(G) / 2 then
      return act;
    fi;
  od;
  return fail;
end);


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
  h := fail;
  if IsPermGroup(G) then
    ##  the orbits of Z form blocks; use the action on them if its kernel
    ##  is Z, or the construction for a central involution
    h := ActionHomomorphism(G, List(Orbits(Z, MovedPoints(G)), Set), OnSets);
    if Size(Image(h)) <> Size(G) / Size(Z) then
      h := fail;
      if Size(Z) = 2 then
        h := nsgi_LargeCentralInvolutionQuotient(G,
               First(GeneratorsOfGroup(Z), x -> Order(x) = 2));
      fi;
    fi;
  fi;
  if h = fail then
    h := NaturalHomomorphismByNormalSubgroup(G, Z);
  fi;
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

##  nsgi_LargeCentralLatticeRefinement( <G>, <m> )
##
##  Colour refinement on the subgroups of order at most 2^<m> of the
##  2-group Z = Z(G) (fail if Z is not a 2-group).  Every such subgroup Y gets
##  the initial colour [ |Y|, the class profile of G/Y ] (computed from
##  G/Z as in nsgi_LargeCentralQuotientProfile); then the colours are
##  refined three times: the new colour of Y is the old colour together with
##  the multisets of the old colours of the subgroups of index 2 in Y and of
##  the subgroups (of order at most 2^<m>) containing Y with index 2.  All
##  steps commute with the automorphisms of G (which permute these subgroups
##  and preserve inclusions and the class profiles of the quotients), so the
##  final multiset of colours is an isomorphism invariant.  The colours are
##  replaced by their positions in the sorted list of colours after every
##  round; the value consists of these sorted lists (which give the meaning
##  of the positions) and the multiset of the final colours.
##
##  For speed, the elements of Z are numbered, and products, powers and
##  subgroups are handled as numbers, tables and sets of numbers.
BindGlobal("nsgi_LargeCentralLatticeRefinement", function(G, m)
  local d, Z, els, nz, mult, one, pw, pos, data, subs, layer, next, H, x,
        n, col, set, hist, below, above, r, new, profile, i, ex;
  Z := Centre(G);
  if Size(Z) = 1 then
    return [];
  fi;
  if not IsPGroup(Z) or PrimePGroup(Z) <> 2 then
    return fail;
  fi;
  d := nsgi_LargeCentralExtensionData(G);
  Z := d[1];
  els := AsSSortedList(Z);
  nz := Length(els);
  pos := x -> PositionSorted(els, x);
  mult := List(els, a -> List(els, b -> pos(a * b)));
  one := pos(One(Z));
  # pw[i][e] = position of els[i]^e, for e = 0 .. exponent of Z
  ex := Exponent(Z);
  pw := List([1 .. nz], i -> List([0 .. ex], e -> pos(els[i]^e)));
  # [ |q|, |q^Q|, St(q) as a set of numbers, w(q) as a number ]
  data := List(d[2], r -> [r[1], r[2], Set(AsList(r[3]), pos), pos(r[4])]);

  # the subgroups of order 2^1 .. 2^m, as sets of numbers
  subs := [];
  layer := [[one]];
  for i in [1 .. m] do
    next := [];
    for H in layer do
      for x in [1 .. nz] do
        if not x in H and pw[x][3] in H then
          AddSet(next, Union(H, List(H, h -> mult[x][h])));
        fi;
      od;
    od;
    if next = [] then
      break;
    fi;
    Append(subs, next);
    layer := next;
  od;
  n := Length(subs);

  # the class profile of G/Y (see nsgi_LargeCentralQuotientProfile)
  profile := function(Y)
    local res, r, SY, seen, z, w, e, q, k;
    res := [];
    for r in data do
      SY := Set(Concatenation(List(r[3], a -> List(Y, b -> mult[a][b]))));
      seen := BlistList([1 .. nz], []);
      for z in [1 .. nz] do
        if not seen[z] then
          for k in SY do
            seen[mult[z][k]] := true;
          od;
          q := r[1];
          w := mult[r[4]][pw[z][q mod ex + 1]];
          e := 1;
          while not pw[w][e + 1] in Y do
            e := e * 2;
          od;
          Add(res, [q * e, r[2] * Length(SY) / Length(Y)]);
        fi;
      od;
    od;
    return Collected(res);
  end;

  col := List(subs, Y -> [Length(Y), profile(Y)]);
  below := List([1 .. n], i -> Filtered([1 .. n], j ->
             Length(subs[i]) = 2 * Length(subs[j]) and
             IsSubsetSet(subs[i], subs[j])));
  above := List([1 .. n], i -> Filtered([1 .. n], j -> i in below[j]));
  set := Set(col);
  hist := [set];
  col := List(col, c -> Position(set, c));
  for r in [1 .. 3] do
    new := List([1 .. n], i -> [col[i], SortedList(col{below[i]}),
                                SortedList(col{above[i]})]);
    set := Set(new);
    Add(hist, set);
    col := List(new, c -> Position(set, c));
  od;
  return rec(value := [hist, Collected(col)], subs := subs, col := col,
             els := els);
end);

BindGlobal("nsgi_LargeCentralLatticeValue", function(G, m)
  local r;
  r := nsgi_LargeCentralLatticeRefinement(G, m);
  if IsRecord(r) then
    return r.value;
  fi;
  return r;
end);

nsgi_Invariants.large_central_lattice_refinement_2 := G ->
  nsgi_LargeCentralLatticeValue(G, 2);

nsgi_Invariants.large_central_lattice_refinement_3 := G ->
  nsgi_LargeCentralLatticeValue(G, 3);

nsgi_Invariants.large_central_lattice_refinement_all := G ->
  nsgi_LargeCentralLatticeValue(G, Log(Size(Centre(G)), 2));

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


##  nsgi_LargeSylow2SubgroupOrbits( <G>, <index> )
##
##  Let S be a Sylow 2-subgroup of G (as a pc group, see nsgi_Sylow2Pc) and
##  A = Aut(S) (computed with autpgrp and stored in S, as for aut_sylow2).
##  The subgroups M of S with Phi(S) <= M and |S:M| = <index> form an
##  A-invariant set; the function returns the list of the A-orbits on this
##  set, each given as the list of the subgroups in the orbit (the first one
##  being a representative).
BindGlobal("nsgi_LargeSylow2SubgroupOrbits", function(G, index)
  local S, F, h, Q, subs, A, auts, seen, orbs, i, j, orb, a, M, pos;
  S := nsgi_Sylow2Pc(G);
  F := FrattiniSubgroup(S);
  h := NaturalHomomorphismByNormalSubgroup(S, F);
  Q := Image(h);
  subs := List(Filtered(AllSubgroups(Q), U -> Index(Q, U) = index),
               U -> PreImage(h, U));
  A := AutomorphismGroup(S);
  auts := GeneratorsOfGroup(A);
  seen := List(subs, M -> false);
  orbs := [];
  for i in [1 .. Length(subs)] do
    if not seen[i] then
      seen[i] := true;
      orb := [i];
      for j in orb do
        for a in auts do
          M := Image(a, subs[j]);
          pos := PositionProperty(subs, X -> X = M);
          if not seen[pos] then
            seen[pos] := true;
            Add(orb, pos);
          fi;
        od;
      od;
      Add(orbs, subs{orb});
    fi;
  od;
  return orbs;
end);

##  For the A-orbits O on the subgroups M of index 2 (respectively 4) of S
##  containing Phi(S) (see nsgi_LargeSylow2SubgroupOrbits): the multiset of
##  [ |O|, the multiset of [ element order, class size ] of the conjugacy
##  classes of M for one M in O ].  As the subgroups in O are isomorphic
##  (via automorphisms of S), the class profile does not depend on the
##  choice of M; as the Sylow 2-subgroups of G are conjugate, the value is
##  an isomorphism invariant of G.  One class computation per orbit.
BindGlobal("nsgi_LargeSylow2SubgroupClassOrbits", function(G, index)
  return Collected(List(nsgi_LargeSylow2SubgroupOrbits(G, index), o ->
    [Length(o), Collected(List(ConjugacyClasses(o[1]), c ->
                           [Order(Representative(c)), Size(c)]))]));
end);

nsgi_Invariants.large_sylow2_index2_class_orbits := G ->
  nsgi_LargeSylow2SubgroupClassOrbits(G, 2);

nsgi_Invariants.large_sylow2_index4_class_orbits := G ->
  nsgi_LargeSylow2SubgroupClassOrbits(G, 4);

##  Let S be a Sylow 2-subgroup of G (as a pc group) and A = Aut(S)
##  (autpgrp).  As Inn(S) <= A, every A-orbit on S is a union of conjugacy
##  classes of S, and A permutes the classes.  The value is the multiset of
##  [ order of x, whether x is in Phi(S), |C_S(x)|, number of classes in the
##  orbit ] over the A-orbits on the conjugacy classes x^S of S.  (The image
##  of a class under an automorphism is found by looking up the image of its
##  representative in a sorted list of the elements of S.)  As the Sylow
##  2-subgroups of G are conjugate, this is an isomorphism invariant of G.
nsgi_Invariants.large_sylow2_aut_class_orbits := function(G)
  local S, A, F, cls, els, idx, i, x, gens, seen, res, orb, j, a, p;
  S := nsgi_Sylow2Pc(G);
  A := AutomorphismGroup(S);
  F := FrattiniSubgroup(S);
  cls := ConjugacyClasses(S);
  els := [];
  idx := [];
  for i in [1 .. Length(cls)] do
    for x in AsList(cls[i]) do
      Add(els, x);
      Add(idx, i);
    od;
  od;
  SortParallel(els, idx);
  gens := GeneratorsOfGroup(A);
  seen := BlistList([1 .. Length(cls)], []);
  res := [];
  for i in [1 .. Length(cls)] do
    if not seen[i] then
      seen[i] := true;
      orb := [i];
      for j in orb do
        for a in gens do
          p := idx[PositionSorted(els, Image(a, Representative(cls[j])))];
          if not seen[p] then
            seen[p] := true;
            Add(orb, p);
          fi;
        od;
      od;
      x := Representative(cls[i]);
      Add(res, [Order(x), x in F, Size(S) / Size(cls[i]), Length(orb)]);
    fi;
  od;
  return Collected(res);
end;

##  Let S be a Sylow 2-subgroup of G (as a pc group).  The value is the
##  multiset of [ chi(1), |ker chi|, multiset of [ |x|, |x^S|, chi(x) ] over
##  the classes x^S ] over the irreducible characters chi of S, computed with
##  the Baum-Clausen algorithm.
nsgi_Invariants.large_sylow2_character_table := function(G)
  local S, T, irr, cls, ord, sz, n;
  S := nsgi_Sylow2Pc(G);
  S := PcGroupCode(CodePcGroup(S), Size(S));
  T := CharacterTable(S);
  irr := IrrBaumClausen(S);
  cls := ConjugacyClasses(T);
  n := Length(cls);
  ord := List(cls, c -> Order(Representative(c)));
  sz := List(cls, Size);
  return Collected(List(irr, c ->
    [c[1], Sum(ClassPositionsOfKernel(c), i -> sz[i]),
     Collected(List([1 .. n], i -> [ord[i], sz[i], c[i]]))]));
end;

##  Colour the conjugacy classes x^G of G by [ |x|, |x^G|, number of square
##  roots of x in G ] and refine the colouring along the squaring map
##  x^G -> (x^2)^G until it is stable; in addition, for each involution z
##  in Z(G), refine it further along the map x^G -> (xz)^G (starting with
##  whether xz is conjugate to x).  Colours are positions in sorted lists of
##  canonical data, so the value, the initial and stable colourings and the
##  multiset of the colourings for the central involutions, is an
##  isomorphism invariant.
nsgi_Invariants.large_class_root_refinement := function(G)
  local cls, reps, n, sz, pos, p2, sqc, i, refine, col, base, zcol, z, zm,
        init;
  cls := ConjugacyClasses(G);
  reps := List(cls, Representative);
  n := Length(cls);
  sz := List(cls, Size);
  pos := x -> PositionProperty(cls, c -> x in c);
  p2 := List(reps, x -> pos(x ^ 2));
  sqc := List(cls, c -> 0);
  for i in [1 .. n] do
    sqc[p2[i]] := sqc[p2[i]] + sz[i];
  od;
  refine := function(col, maps)
    local old, new, s;
    repeat
      old := Length(Set(col));
      new := List([1 .. n], i ->
                  Concatenation([col[i]], List(maps, m -> col[m[i]])));
      s := Set(new);
      col := List(new, x -> Position(s, x));
    until Length(s) = old;
    return [s, Collected(col), col];
  end;
  init := List([1 .. n], i -> [Order(reps[i]), sz[i], sqc[i] / sz[i]]);
  col := List(init, x -> Position(Set(init), x));
  base := refine(col, [p2]);
  zcol := [];
  for z in Filtered(Elements(Centre(G)), z -> Order(z) = 2) do
    zm := List(reps, x -> pos(x * z));
    col := List([1 .. n], i -> [base[3][i], zm[i] = i]);
    col := List(col, x -> Position(Set(col), x));
    Add(zcol, refine(col, [p2, zm]){[1, 2]});
  od;
  return [Collected(init), base{[1, 2]}, Collected(zcol)];
end;


#############################################################################
##
##  Quotients by minimal normal subgroups identified recursively
##
##  For a normal subgroup N of G with |G/N| covered by PerfectId (including
##  the orders of the trees in this file), PerfectId(G/N) is an isomorphism
##  invariant of the pair (G, N).  The multiset of these identifiers over a
##  set of normal subgroups that is invariant under Aut(G) (for example all
##  minimal normal subgroups) is therefore an isomorphism invariant of G.
##  Here G/N is constructed with NaturalHomomorphismByNormalSubgroup, and its
##  degree is reduced with SmallerDegreePermutationRepresentation.
##  The trees used for G/N are those for smaller orders, so there is no
##  circularity.
##

##  PerfectId(G/N), or fail if |G/N| is not covered by PerfectId.  For a
##  central N of order 2, G/N is built with
##  nsgi_LargeCentralInvolutionQuotient.
BindGlobal("nsgi_LargeQuotientId", function(G, N)
  local Q;
  if not ValueGlobal("nsgi_IsCoveredOrder")(Size(G) / Size(N)) then
    return fail;
  fi;
  if Size(N) = 2 and IsPermGroup(G) and IsSubset(Centre(G), N) then
    Q := nsgi_LargeCentralInvolutionQuotient(G,
           First(GeneratorsOfGroup(N), x -> Order(x) = 2));
    if Q <> fail then
      Q := Image(SmallerDegreePermutationRepresentation(Image(Q)));
      return PerfectId(Q, rec(IsPerfect := true));
    fi;
  fi;
  ##  The orbits of the normal subgroup N form a block system; if the
  ##  kernel of the action on the blocks is N, this gives G/N directly.
  Q := Image(ActionHomomorphism(G, List(Orbits(N, MovedPoints(G)), Set),
                                OnSets));
  if Size(Q) <> Size(G) / Size(N) then
    Q := Image(NaturalHomomorphismByNormalSubgroup(G, N));
  fi;
  Q := Image(SmallerDegreePermutationRepresentation(Q));
  return PerfectId(Q, rec(IsPerfect := true));
end);

##  The multiset of [ |Y|, PerfectId(G/Y) ] for the subgroups Y of order 2
##  of Z(G) (fail entries for orders not covered).
nsgi_Invariants.large_central_involution_quotient_ids := G ->
  Collected(List(Filtered(Elements(Centre(G)), z -> Order(z) = 2), z ->
    nsgi_LargeQuotientId(G, Subgroup(G, [z]))));

##  A cheaper variant of large_central_involution_quotient_ids.  For the
##  subgroups Y of order 2 of Z = Z(G), let p(Y) be the class profile of
##  G/Y (nsgi_LargeCentralQuotientProfile, computed from G/Z only).  The
##  subgroups Y are partitioned by p(Y); let C be the part of smallest size,
##  and among those the one with the smallest p(Y) (in GAP's ordering).  This
##  choice of C is invariant under Aut(G).  The value is [ the multiset of
##  the p(Y), p(C), the multiset of PerfectId(G/Y) for Y in C ].
nsgi_Invariants.large_central_involution_quotient_ids_min := function(G)
  local d, Ys, ps, vals, sizes, best, C;
  if Size(Centre(G)) = 1 then
    return [];
  fi;
  d := nsgi_LargeCentralExtensionData(G);
  Ys := List(Filtered(Elements(d[1]), z -> Order(z) = 2), z ->
             Subgroup(d[1], [z]));
  ps := List(Ys, Y -> nsgi_LargeCentralQuotientProfile(d[1], d[2], Y));
  vals := Set(ps);
  sizes := List(vals, v -> Number(ps, p -> p = v));
  best := vals[Position(sizes, Minimum(sizes))];
  C := Ys{Positions(ps, best)};
  return [Collected(ps), best,
          Collected(List(C, Y -> nsgi_LargeQuotientId(G, Y)))];
end;

##  The involutions z in Z(G), partitioned by the key [ the list of the
##  characteristic subgroups U of G (see below) with z in U, the class
##  profile of G/<z> as in large_central_involution_quotient_ids_min ].
##  The parts are sorted by [ size, key ], which is invariant under Aut(G).
##  Returns [ the multiset of keys, the list of parts [ size, key, the
##  involutions ] ].
BindGlobal("nsgi_LargeCentralInvolutionParts", function(G)
  local d, R, S, chars, zs, keys, parts;
  d := nsgi_LargeCentralExtensionData(G);
  R := RadicalGroup(G);
  S := SylowSubgroup(G, 2);
  chars := [DerivedSubgroup(R), FrattiniSubgroup(R), Agemo(R, 2), Centre(R),
            Agemo(Centre(G), 2), DerivedSubgroup(S), FrattiniSubgroup(S),
            Agemo(S, 2), Centre(S), CommutatorSubgroup(R, G)];
  zs := Filtered(Elements(d[1]), z -> Order(z) = 2);
  keys := List(zs, z -> [List(chars, U -> z in U),
      nsgi_LargeCentralQuotientProfile(d[1], d[2], Subgroup(d[1], [z]))]);
  parts := List(Set(keys), k -> [Number(keys, x -> x = k), k,
                                 zs{Positions(keys, k)}]);
  Sort(parts, function(a, b) return a{[1, 2]} < b{[1, 2]}; end);
  return [Collected(keys), parts];
end);

##  large_central_involution_quotient_part<i>: for the i-th part P of
##  nsgi_LargeCentralInvolutionParts(G) (if there is one): [ the multiset of
##  keys, the key of P, the multiset of PerfectId(G/<z>) for z in P ].  Each
##  stage identifies only the quotients of one part.
for i in [1 .. 10] do
  nsgi_Invariants.(Concatenation("large_central_involution_quotient_part",
                                 String(i))) := function(i)
    return function(G)
      local p;
      if Size(Centre(G)) = 1 then
        return [];
      fi;
      p := nsgi_LargeCentralInvolutionParts(G);
      if Length(p[2]) < i then
        return [p[1]];
      fi;
      return [p[1], p[2][i][2], Collected(List(p[2][i][3], z ->
                 nsgi_LargeQuotientId(G, Subgroup(G, [z]))))];
    end;
  end(i);
od;
Unbind(i);

##  The multiset of [ |N|, PerfectId(G/N) ] for the minimal normal
##  subgroups N of G.
nsgi_Invariants.large_minimal_normal_quotient_ids := G ->
  Collected(List(MinimalNormalSubgroups(G), N ->
    [Size(N), nsgi_LargeQuotientId(G, N)]));

##  As large_minimal_normal_quotient_ids, for the minimal normal subgroups
##  not contained in Z(G) only.
nsgi_Invariants.large_minimal_normal_quotient_ids_noncentral := G ->
  Collected(List(Filtered(MinimalNormalSubgroups(G), N ->
                          not IsSubset(Centre(G), N)), N ->
    [Size(N), nsgi_LargeQuotientId(G, N)]));

##  PerfectId(H) for a perfect subgroup H of G, or [ |H| ] if |H| is not
##  covered by PerfectId (in particular [ 1 ] if H is trivial).
BindGlobal("nsgi_LargeSubgroupId", function(H)
  if Size(H) = 1 or not ValueGlobal("nsgi_IsCoveredOrder")(Size(H)) then
    return [Size(H)];
  fi;
  H := Image(SmallerDegreePermutationRepresentation(
               Group(GeneratorsOfGroup(H))));
  return PerfectId(H, rec(IsPerfect := true));
end);

##  A list of pairs [ name, N ] of characteristic subgroups N of G contained
##  in R = O_2(G): Z(G), Z(R), R', Phi(R), [R,G], Omega_1(Z(R)), Agemo_1(R),
##  the terms of the lower exponent-2 central series of R and of the series
##  R >= [R,G] >= [R,G,G] >= ...  (all canonical, hence characteristic).
##  The subgroups are computed in a pc group isomorphic to R and mapped
##  back to G.
BindGlobal("nsgi_LargeCharacteristic2Subgroups", function(G)
  local R, iso, P, back, res, i, s, N, M;
  R := PCore(G, 2);
  if Size(R) = 1 then
    return [];
  fi;
  iso := IsomorphismPcGroup(R);
  P := Image(iso);
  back := U -> PreImage(iso, U);
  res := [["Z(G)", Centre(G)], ["Z(R)", back(Centre(P))],
          ["R'", back(DerivedSubgroup(P))],
          ["Phi(R)", back(FrattiniSubgroup(P))],
          ["Omega1(Z(R))", back(Omega(Centre(P), 2, 1))],
          ["Agemo1(R)", back(Agemo(P, 2))]];
  s := PCentralSeries(P, 2);
  for i in [2 .. Length(s)] do
    Add(res, [Concatenation("P", String(i)), back(s[i])]);
  od;
  N := R;
  i := 1;
  while Size(N) > 1 do
    M := CommutatorSubgroup(N, G);
    if Size(M) = Size(N) then
      break;
    fi;
    N := M;
    i := i + 1;
    Add(res, [Concatenation("[R,G;", String(i), "]"), N]);
  od;
  return res;
end);

##  For the characteristic subgroups N of G in
##  nsgi_LargeCharacteristic2Subgroups: the list of [ name, |N|,
##  PerfectId(G/N) ] (fail if |G/N| is not covered by PerfectId).  The
##  quotients by different subgroups with the same name are taken in a fixed
##  order, so the list is an isomorphism invariant.
nsgi_Invariants.large_characteristic_series_quotient_ids := function(G)
  local res, x, N;
  res := [];
  for x in nsgi_LargeCharacteristic2Subgroups(G) do
    N := x[2];
    if 1 < Size(N) and Size(N) < Size(G) then
      Add(res, [x[1], Size(N), nsgi_LargeQuotientId(G, N)]);
    else
      Add(res, [x[1], Size(N)]);
    fi;
  od;
  return res;
end;

##  The multiset of [ |G:M|, PerfectId(M^infinity) ] over the conjugacy
##  classes of non-solvable maximal subgroups M of G (M^infinity the perfect
##  residuum; [ |M^infinity| ] instead of the identifier if its order is not
##  covered).
nsgi_Invariants.large_maximal_residuum_ids := G ->
  Collected(List(Filtered(MaximalSubgroupClassReps(G), M ->
                          not IsSolvableGroup(M)), M ->
    [Index(G, M), nsgi_LargeSubgroupId(PerfectResiduum(M))]));

##  A cheaper variant of large_maximal_residuum_ids.  For the conjugacy
##  classes of non-solvable maximal subgroups M of G, let key(M) be the pair
##  [ |G:M|, the multiset of [ element order, class size ] of the conjugacy
##  classes of M^infinity ].  Let k be the key value that occurs for the
##  fewest classes (the smallest such value in GAP's ordering, if there are
##  several); this choice is invariant under Aut(G).  The value is [ the
##  multiset of the keys, the multiset of PerfectId(M^infinity) for the
##  classes with key(M) = k ].
nsgi_Invariants.large_maximal_residuum_ids_min := function(G)
  local res, keys, vals, sizes, k;
  res := List(Filtered(MaximalSubgroupClassReps(G), M ->
                       not IsSolvableGroup(M)), M ->
              [Index(G, M), PerfectResiduum(M)]);
  if res = [] then
    return [];
  fi;
  keys := List(res, x -> [x[1], Collected(List(ConjugacyClasses(x[2]), c ->
                                  [Order(Representative(c)), Size(c)]))]);
  vals := Set(keys);
  sizes := List(vals, v -> Number(keys, x -> x = v));
  k := vals[Position(sizes, Minimum(sizes))];
  return [Collected(keys), Collected(List(Filtered([1 .. Length(res)], i ->
            keys[i] = k), i -> nsgi_LargeSubgroupId(res[i][2])))];
end;

##  Let C be the set of subgroups Y of order 2 of Z(G) whose final colour in
##  nsgi_LargeCentralLatticeRefinement(G, 3) occurs least often among the
##  subgroups of order 2 (the smallest such colour, if there are several).
##  C is invariant under Aut(G).  The value is [ the value of the colour
##  refinement, the multiset of PerfectId(G/Y) for Y in C ].
nsgi_Invariants.large_central_lattice_quotient_ids := function(G)
  local r, inv, cols, sizes, best, C;
  r := nsgi_LargeCentralLatticeRefinement(G, 3);
  if not IsRecord(r) then
    return r;
  fi;
  inv := Filtered([1 .. Length(r.subs)], i -> Length(r.subs[i]) = 2);
  cols := Set(r.col{inv});
  sizes := List(cols, c -> Number(inv, i -> r.col[i] = c));
  best := cols[Position(sizes, Minimum(sizes))];
  C := Filtered(inv, i -> r.col[i] = best);
  return [r.value, Collected(List(C, i -> nsgi_LargeQuotientId(G,
            Subgroup(G, List(r.subs[i], j -> r.els[j])))))];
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
##  separates them.  The sets for order 1966080 are not separated by any
##  invariant found so far (ANUPQ fails on their Sylow 2-subgroups), nor by
##  the isomorphism tests of Sylow 2-subgroups below; there the isomorphism
##  test is the last node on the path, without fallback.  (The sets
##  {1539, 1541} and {1660, 1662} of order 1966080 were in this list
##  until version 1.3; they are now separated by the invariant
##  large_sylow2_quotient_aut_orders, see below.)
##  For each such set there is an invariant large_isomorphism_n_k1_..._km,
##  which is only used in the tree node for exactly these groups: it returns
##  the first k_i (i < m) such that G is isomorphic to PerfectGroup(n,k_i),
##  and k_m otherwise.  Since G is isomorphic to exactly one of these
##  groups, this identifies G; but IsomorphismGroups takes about a minute.
##  For order 1966080 the result is not deduced by elimination: the
##  invariant returns k_i only for an isomorphism to PerfectGroup(n,k_i)
##  that has been checked (a homomorphism whose images generate), and fail
##  if there is none; IsomorphismGroups has been seen to return fail for
##  isomorphic groups of this order.
##
BindGlobal("nsgi_LargeIsomorphismBlocks", [
  [245760, [27, 28]], [245760, [268, 269]],
  [1966080, [2727, 2728]],
  [1966080, [2730, 2732]], [1966080, [2805, 2806]], [1966080, [2866, 2867]],
  [1966080, [2882, 2883]], [1966080, [2920, 2921]], [1966080, [5644, 5647]],
  [1966080, [5713, 5716]] ]);

BindGlobal("nsgi_LargeIsomorphismStage", block ->
  Concatenation("large_isomorphism_", String(block[1]), "_",
                JoinStringsWithSeparator(List(block[2], String), "_")));

##  Whether iso is an isomorphism from G onto H (checked): the images of the
##  generators of G define a homomorphism onto H, and |G| = |H|.
BindGlobal("nsgi_LargeIsCheckedIsomorphism", function(iso, G, H)
  local gens, imgs;
  gens := MappingGeneratorsImages(iso)[1];
  imgs := MappingGeneratorsImages(iso)[2];
  return Size(G) = Size(H) and Size(Subgroup(G, gens)) = Size(G) and
         Size(Subgroup(H, imgs)) = Size(H) and
         GroupHomomorphismByImages(G, H, gens, imgs) <> fail;
end);

Perform(nsgi_LargeIsomorphismBlocks, function(block)
  if block[1] = 1966080 then
    nsgi_Invariants.(nsgi_LargeIsomorphismStage(block)) := function(G)
      local k, H, iso;
      Info(InfoWarning, 1, "PerfectId: the groups ", block[2], " of order ",
           block[1], " are not separated by invariants; ",
           "using IsomorphismGroups, which may take very long");
      for k in block[2] do
        H := Group(GeneratorsOfGroup(PerfectGroup(block[1], k)));
        iso := IsomorphismGroups(G, H);
        if iso <> fail and nsgi_LargeIsCheckedIsomorphism(iso, G, H) then
          return k;
        fi;
        # IsomorphismGroups(G, H) has returned fail for isomorphic groups
        # where IsomorphismGroups(H, G) found an isomorphism
        iso := IsomorphismGroups(H, G);
        if iso <> fail and nsgi_LargeIsCheckedIsomorphism(iso, H, G) then
          return k;
        fi;
      od;
      return fail;
    end;
    return;
  fi;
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
##  Isomorphism tests of Sylow 2-subgroups
##
##  For each set [k_1, ..., k_m] of groups of order n in
##  nsgi_LargeSylow2IsomorphismBlocks, the Sylow 2-subgroups of the groups
##  PerfectGroup(n,k_i) are pairwise non-isomorphic.  For the first seven
##  sets this follows from their different standard presentations
##  (sylow2_standard_code, computed with ANUPQ); for the others it was shown
##  with PatheticIsomorphism (pairwise, and on random isomorphic copies).
##  The invariant large_sylow2_isomorphism_n_k1_..._km is only used in the
##  tree node for exactly these groups.  It computes a Sylow 2-subgroup S of
##  G as a pc group and returns the first k_i such that PatheticIsomorphism
##  finds an isomorphism from S onto a Sylow 2-subgroup of
##  PerfectGroup(n,k_i) that has been checked (as in
##  nsgi_LargeIsCheckedIsomorphism); fail if there is none.  Since G is
##  isomorphic to exactly one of these groups and their Sylow 2-subgroups
##  are pairwise non-isomorphic, a checked isomorphism identifies G; the
##  result is never deduced by elimination.
##  PatheticIsomorphism is called directly: for p-groups of order > 2000,
##  IsomorphismGroups uses ANUPQ if it is loaded, and pq fails on these
##  2-groups of order 2^17.  Each call takes a few seconds.
##
BindGlobal("nsgi_LargeSylow2IsomorphismBlocks", [
  [1966080, [63, 73]], [1966080, [148, 155]], [1966080, [151, 161]],
  [1966080, [197, 200, 205]], [1966080, [153, 160]], [1966080, [241, 242]],
  [1966080, [71, 72]],
  [1966080, [54, 58]], [1966080, [176, 179]], [1966080, [283, 284]],
  [1966080, [518, 519]], [1966080, [523, 525, 531, 532]],
  [1966080, [524, 527]], [1966080, [526, 528, 529, 534]],
  [1966080, [530, 533]], [1966080, [536, 537]], [1966080, [542, 545]],
  [1966080, [543, 544]], [1966080, [1673, 1674]], [1966080, [1681, 1682]] ]);

BindGlobal("nsgi_LargeSylow2IsomorphismStage", block ->
  Concatenation("large_sylow2_isomorphism_", String(block[1]), "_",
                JoinStringsWithSeparator(List(block[2], String), "_")));

##  A Sylow 2-subgroup of G as a pc group.
BindGlobal("nsgi_LargeSylow2PcGroup", G ->
  PcGroupWithPcgs(Pcgs(SylowSubgroup(G, 2))));

Perform(nsgi_LargeSylow2IsomorphismBlocks, function(block)
  nsgi_Invariants.(nsgi_LargeSylow2IsomorphismStage(block)) := function(G)
    local S, k, T, iso;
    if not IsBoundGlobal("PatheticIsomorphism") then
      return fail;
    fi;
    S := nsgi_LargeSylow2PcGroup(G);
    for k in block[2] do
      T := nsgi_LargeSylow2PcGroup(PerfectGroup(block[1], k));
      iso := ValueGlobal("PatheticIsomorphism")(S, T);
      if iso <> fail and nsgi_LargeIsCheckedIsomorphism(iso, S, T) then
        return k;
      fi;
    od;
    return fail;
  end;
end);


#############################################################################
##
##  Automorphism group orders of quotients of a Sylow 2-subgroup
##
##  Let S be a Sylow 2-subgroup of G (as a pc group), M = Z(S) meet
##  gamma_4(S) (gamma_i the lower central series), Q = S/M, and
##  L = gamma_3(Q).  The invariant large_sylow2_quotient_aut_orders is the
##  multiset of the orders |Aut(Q/N)|, where N runs over all subgroups of
##  order 2 of L; the orders are computed with AutomorphismGroupPGroup
##  (autpgrp).  (If S or Q has nilpotency class less than 3, the last term
##  of the lower central series is used instead of gamma_4(S) or
##  gamma_3(Q).)
##
##  The value depends only on the isomorphism type of G: the Sylow
##  2-subgroups of G are conjugate, M is characteristic in S, L is
##  characteristic in Q, and the multiset runs over all subgroups N of
##  order 2 of L, so no choice is made; |Aut(Q/N)| depends only on the
##  isomorphism type of Q/N.  Collected sorts the integers.
##
##  It separates the groups PerfectGroup(1966080,k) for k in {1539, 1541}
##  and in {1660, 1662}, which no other invariant found so far separates:
##  in both cases |M| = 4 and |Q| = 2^15, and the values are
##  [ [2^30, 6], [2^35*3^2, 1] ] and [ [2^29, 6], [2^35*3^2, 1] ] for 1539
##  and 1541, and [ [2^32, 6], [2^42*3^2, 1] ] and
##  [ [2^33, 6], [2^42*3^2, 1] ] for 1660 and 1662.  (Magma confirms that
##  the quotients Q are not isomorphic, and that the six quotients Q/N
##  with different values are not isomorphic.)  The values were checked on
##  three random conjugates of each of the four groups.  It takes about
##  1.5 s; it is only used in the tree nodes for these two pairs.
##
nsgi_Invariants.large_sylow2_quotient_aut_orders := function(G)
  local S, L, M, Q;
  S := nsgi_LargeSylow2PcGroup(G);
  L := LowerCentralSeries(S);
  M := Intersection(Centre(S), L[Minimum(4, Length(L))]);
  Q := PcGroupWithPcgs(Pcgs(S / M));
  L := LowerCentralSeries(Q);
  L := L[Minimum(3, Length(L))];
  return Collected(List(Filtered(AllSubgroups(L), N -> Size(N) = 2), N ->
    AutomorphismGroupPGroup(PcGroupWithPcgs(Pcgs(Q / N))).size));
end;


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
    # a Sylow 2-subgroup isomorphism node, see
    # nsgi_LargeSylow2IsomorphismBlocks (preferred to all invariants)
    block := First(nsgi_LargeSylow2IsomorphismBlocks, b ->
                   b[1] = n and Set(b[2]) = Set(ids));
    if block <> fail then
      return rec(stage := nsgi_LargeSylow2IsomorphismStage(block),
                 values := ShallowCopy(block[2]),
                 children := ShallowCopy(block[2]));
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
        # an isomorphism test node, see nsgi_LargeIsomorphismBlocks and
        # nsgi_LargeSylow2IsomorphismBlocks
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
##  Write the list <trees> of tree records to the files in
##  nsgi_LargeTreeFiles: each file whose orders occur in <trees> is
##  rewritten with the trees for its orders (sorted by order); the other
##  files are not changed.  The trees are used in the current session.
BindGlobal("nsgi_LargeWriteTrees", function(trees)
  local i, ts, file, out, t;
  trees := SortedList(trees, function(a, b) return a.order < b.order; end);
  for i in [1 .. Length(nsgi_LargeTreeFiles)] do
    ts := Filtered(trees, t -> t.order in nsgi_LargeTreeFiles[i][2]);
    if ts <> [] then
      file := nsgi_LargeTreeFilePath(i);
      # without formatting: no indentation, which would dominate the size
      out := OutputTextFile(file, false);
      SetPrintFormattingStatus(out, false);
      PrintTo(out,
        "# PerfectId decision trees for the orders ",
        JoinStringsWithSeparator(List(ts, t -> String(t.order)), ", "),
        ".\n",
        "# See gap/perfectid/perfectid_large.gi and gap/perfectid/trees.gi.\n",
        "return [\n");
      for t in ts do
        PrintTo(out, "\n# order ", t.order, "\n", t, ",\n");
      od;
      PrintTo(out, "\n];\n");
      CloseStream(out);
      Unbind(nsgi_LargeCache.files[i]);
    fi;
  od;
end);

##  nsgi_LargeWriteTree( <tree> )
##
##  Add the tree record <tree> to its file, replacing any tree for the same
##  order; the other files are not read or changed.
BindGlobal("nsgi_LargeWriteTree", function(tree)
  nsgi_LargeWriteTrees(Concatenation(Filtered(
    nsgi_LargeFileTrees(nsgi_LargeTreeFileIndex(tree.order)),
    t -> t.order <> tree.order), [tree]));
end);
