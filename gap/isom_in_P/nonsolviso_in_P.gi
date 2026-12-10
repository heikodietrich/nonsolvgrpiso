#############################################################################
##
##  nonsolviso_in_P.gi                                 nonsolvgrpiso package
##
##  C. Archer and H. Dietrich, "Supplement flags and isomorphisms of
##  non-solvable groups"; references to definitions, results and lines of
##  Algorithm 1 are to this paper.
##
##  Final code streamlined and tested with Claude Pro
##
#############################################################################
##
##  Main functions, for non-solvable groups G1 and G2:
##
##  IsIsomorphicNonsolvableGroups_inP( G1, G2 )
##      non-constructive test: returns true or false if G1 and G2 are
##      isomorphic or not, and fail (unsupported) if the perfect residua
##      cannot be distinguished and one of them cannot be identified or does
##      not lie in \mathcal{P}
##
##  IsomorphismNonsolvableGroups_inP( G1, G2 )
##      constructive test: returns an isomorphism G1 -> G2, or false if G1
##      and G2 are not isomorphic, and fail (unsupported) if the perfect
##      residua are isomorphic but do not lie in \mathcal{P}
##      [Will be slow if residuum is not (P)SL2(p).]
##
##  All other functions start with nsgi_; the database nsgi_PerfectDatabase
##  is in perfect_db.gi.
##
#############################################################################


#############################################################################
#############################################################################
##
##  Non-constructive isomorphism test
##
#############################################################################
#############################################################################


#############################################################################
##  input:   a positive integer n
##  output:  the prime p > 3 with n = p(p^2-1)/2 or n = p(p^2-1), or fail
##  comment: a perfect group of order n is then PSL(2,p) or SL(2,p)
##           (Proposition 4.1)
##
BindGlobal( "nsgi_SL2Prime", function( n )
    local p;
    p := 5;
    while p * ( p^2 - 1 ) / 2 <= n do
        if IsPrimeInt( p ) and ( n = p * ( p^2 - 1 ) / 2 or n = p * ( p^2 - 1 ) ) then
            return p;
        fi;
        p := p + 2;
    od;
    return fail;
end );


#############################################################################
##  input:   a perfect group P
##  output:  [n, k] such that P is isomorphic to PerfectGroup(n, k), or fail
##  comment: PSL(2,p) and SL(2,p) are identified by their order, the only
##           perfect group of this order (Proposition 4.1), so [|P|, 1] is
##           returned without PerfectId
##
BindGlobal( "nsgi_IdPerfect", function( P )
    if nsgi_SL2Prime( Size( P ) ) <> fail then
        return [ Size( P ), 1 ];
    fi;
    return PerfectId( P, rec( IsPerfect := true ) );
end );


#############################################################################
##  input:   [n, k] as returned by nsgi_IdPerfect
##  output:  the entry [n, k, |Z(P)|, |Out(P)|, nr] of nsgi_PerfectDatabase
##           for P = PerfectGroup(n, k), or fail if there is none
##  comment: the database is sorted, so binary search is used
##
BindGlobal( "nsgi_PerfectDbEntry", function( id )
    local i;
    i := PositionSorted( nsgi_PerfectDatabase, id );
    if i <= Length( nsgi_PerfectDatabase ) and
       nsgi_PerfectDatabase[i]{ [ 1, 2 ] } = id then
        return nsgi_PerfectDatabase[i];
    fi;
    return fail;
end );


#############################################################################
##  input:   [n, k] as returned by nsgi_IdPerfect
##  output:  true if PerfectGroup(n, k) lies in \mathcal{P}, false if not,
##           and fail if this is not known (no database entry, and not
##           PSL(2,p) or SL(2,p))
##  comment: Definition 1.1 with the database entry [n, k, |Z(P)|, |Out(P)|, nr],
##           where nr is the number of Aut(P)-classes of outer involutions
##
BindGlobal( "nsgi_IdInClassP", function( id )
    local e;
    e := nsgi_PerfectDbEntry( id );
    if e <> fail then
        return e[3] <= 2 and ( e[4] = 1 or ( e[4] = 2 and e[5] = 1 ) );
    elif nsgi_SL2Prime( id[1] ) <> fail then
        return true;
    fi;
    return fail;
end );


#############################################################################
##  input:   a group G with perfect residuum P in \mathcal{P}, C = C_G(P)
##           and Zp = Z(P)
##  output:  the supplement flag (S, C, Zp) of G as rec( S, C, Z, iso, x ),
##           where S, C, Z are pc groups, iso is an isomorphism from S <= G
##           onto the pc group S, and x in S \ C (or x = fail if S = C);
##           iso and x are used in the constructive test only
##  comment: Lemma 3.2 d): S = C if G = PC, and otherwise S = <C, x> for any
##           x in G \ PC with x^2 in C; we take x = y^m for random y in G,
##           where |y| = 2^e m with m odd (Section 5.1)
##
BindGlobal( "nsgi_SupplementFlag", function( G, P, C, Zp )
    local PC, S, y, o, x, iso;
    PC := ClosureGroup( C, P );
    S := C;
    x := fail;
    if Size( PC ) < Size( G ) then
        repeat
            y := Random( G );
            o := Order( y );
            x := y^( o / 2^PValuation( o, 2 ) );
        until not x in PC and x^2 in C;
        S := ClosureGroup( C, x );
    fi;
    iso := IsomorphismPcGroup( S );
    return rec( S := Image( iso ), C := Image( iso, C ), Z := Image( iso, Zp ),
                iso := iso, x := x );
end );


#############################################################################
##  input:   supplement flags F1 and F2 as returned by nsgi_SupplementFlag
##  output:  an isomorphism F1.S -> F2.S of supplement flags, or fail
##  comment: Section 5.1: if sigma: S1 -> S2 is an isomorphism, then the
##           flags are isomorphic if and only if (sigma(C1), sigma(Z1)) lies
##           in the Aut(S2)-orbit of (C2, Z2); the orbit is computed with a
##           Schreier vector, so that an automorphism mapping one pair to the
##           other can be read off.  Quick necessary conditions:
##           C1 = C2, S1/Z1 = S2/Z2 and C1/Z1 = C2/Z2 up to isomorphism,
##           tested with orders, abelian invariants and (where available)
##           IdGroup.  The isomorphism sigma is computed with GAP's
##           IsomorphismGroups (for solvable groups of order at most 2000
##           with available IdGroup, this uses the SmallGroups library), and
##           Aut(S2) with AutomorphismGroupPGroup (autpgrp) if S2 is a
##           p-group, and with AutomorphismGroup otherwise.
##           Since [S2 : C] <= 2, C is the kernel of a homomorphism
##           S2 -> GF(2), stored as its values e on Pcgs(S2), and Z (of order
##           <= 2) is stored as its set of elements.  An automorphism a of S2
##           maps (C, Z) to (a^-1(C), a^-1(Z)), and e to M e, where the rows
##           of M are the exponents of the images under a of Pcgs(S2).
##
BindGlobal( "nsgi_IsomorphismFlags", function( F1, F2 )
    local same, S, sigma, pcgs, key, goal, orb, back, seen, A, auts, mats, invs,
          i, j, k, a, img;
    same := function( H1, H2 )      # false if H1, H2 are not isomorphic
        return Size( H1 ) = Size( H2 ) and AbelianInvariants( H1 ) = AbelianInvariants( H2 )
               and ( not IdGroupsAvailable( Size( H1 ) ) or IdGroup( H1 ) = IdGroup( H2 ) );
    end;
    if Size( F1.S ) <> Size( F2.S ) or Size( F1.Z ) <> Size( F2.Z ) or
       not same( F1.C, F2.C ) then
        return fail;
    elif Size( F1.Z ) = 2 and not ( same( F1.S / F1.Z, F2.S / F2.Z ) and
                                    same( F1.C / F1.Z, F2.C / F2.Z ) ) then
        return fail;
    fi;
    S := F2.S;
    sigma := IsomorphismGroups( F1.S, S );
    if sigma = fail then return fail; fi;
    pcgs := Pcgs( S );
    key := function( C, Z )
        return [ List( pcgs, function( g ) if g in C then return 0; fi; return 1; end ),
                 AsSSortedList( Z ) ];
    end;
    goal := key( F2.C, F2.Z );
    orb := [ key( Image( sigma, F1.C ), Image( sigma, F1.Z ) ) ];
    if orb[1] = goal then return sigma; fi;
    if IsPGroup( S ) then
        A := AutomorphismGroupPGroup( S );
        auts := Concatenation( A.glAutos, A.agAutos );
    else
        auts := GeneratorsOfGroup( AutomorphismGroup( S ) );
    fi;
    mats := List( auts, a -> List( pcgs, g -> ExponentsOfPcElement( pcgs, Image( a, g ) ) ) );
    invs := List( auts, Inverse );
    back := [ fail ];       # orb[i] is the image of orb[back[i][1]] under invs[back[i][2]]
    seen := [ orb[1] ];
    i := 1;
    while i <= Length( orb ) do
        for j in [ 1 .. Length( auts ) ] do
            img := [ List( mats[j] * orb[i][1], x -> x mod 2 ),
                     Set( orb[i][2], z -> Image( invs[j], z ) ) ];
            if img = goal then
                a := invs[j];
                k := i;
                while k > 1 do
                    a := invs[ back[k][2] ] * a;
                    k := back[k][1];
                od;
                return sigma * a;
            elif not img in seen then
                AddSet( seen, img );
                Add( orb, img );
                Add( back, [ i, j ] );
            fi;
        od;
        i := i + 1;
    od;
    return fail;
end );


#############################################################################
##  input:   non-solvable groups G1 and G2
##  output:  true or false if G1 and G2 are isomorphic or not, and fail
##           (unsupported) if the perfect residua have the same order and
##           one of them cannot be identified, or if they are isomorphic but
##           do not lie in \mathcal{P}
##  comment: the comments "line k" refer to Algorithm 1; as in Algorithm 1,
##           G1 and G2 are compared only if line 4 does not return fail, but
##           non-isomorphic residua (different orders or IDs) give false
##           even if they do not lie in \mathcal{P}
##
InstallGlobalFunction( IsIsomorphicNonsolvableGroups_inP, function( G1, G2 )
    local G, P, id, C, Zp, k, F;
    if IsSolvableGroup( G1 ) or IsSolvableGroup( G2 ) then
        Error( "IsIsomorphicNonsolvableGroups_inP: the groups must be non-solvable" );
    fi;

    # line 1
    if Size( G1 ) <> Size( G2 ) then return false;  fi;

    # line 2
    G := List( [ G1, G2 ], H -> Image( IsomorphismPermGroup( H ) ) );
    P := List( G, PerfectResiduum );

    # part of line 5: residua of different orders are not isomorphic
    if Size( P[1] ) <> Size( P[2] ) then return false; fi;

    # line 3, and line 4 for residua that cannot be identified
    id := List( P, nsgi_IdPerfect );
    if fail in id then return fail; fi;

    # line 5
    if id[1] <> id[2] then return false; fi;

    # line 4 for the membership in \mathcal{P} (Definition 1.1), via
    # nsgi_PerfectDatabase (nsgi_IdInClassP); IDs without entry are
    # supported only for PSL(2,p) and SL(2,p)
    if nsgi_IdInClassP( id[1] ) <> true then return fail; fi;

    # line 6; [G : PC] = |G| |Z(P)| / ( |P| |C| ), since P meet C = Z(P) (Lemma 2.1)
    C := List( [ 1, 2 ], i -> Centralizer( G[i], P[i] ) );
    Zp := List( P, Centre );
    k := List( [ 1, 2 ],
               i -> Size( G[i] ) * Size( Zp[i] ) / ( Size( P[i] ) * Size( C[i] ) ) );

    # line 7
    if k[1] <> k[2] then
        return false;
    fi;

    # line 8
    F := List( [ 1, 2 ], i -> nsgi_SupplementFlag( G[i], P[i], C[i], Zp[i] ) );

    # line 9
    return nsgi_IsomorphismFlags( F[1], F[2] ) <> fail;
end );


#############################################################################
#############################################################################
##
##  Constructive isomorphism test
##
#############################################################################
#############################################################################


#############################################################################
##  input:   isomorphic perfect groups P1 and P2
##  output:  an isomorphism P1 -> P2
##  comment: if P1 and P2 are PSL(2,p) or SL(2,p), then we use the
##           constructive recognition of the recog package (Kantor-Seress,
##           implemented by Brooksbank): SLCR.SL2DataStructure finds the
##           images of the elementary matrices [[1,0],[1,1]] and [[1,1],[0,1]]
##           under some isomorphism; mapping these standard generators of P1
##           to those of P2 gives an isomorphism.  Otherwise, or if this
##           fails, we use IsomorphismGroups.
##           SLCR.SL2DataStructure is an internal (undocumented) function of
##           the recog package.  It is therefore only used if it exists, its
##           result is checked (GroupHomomorphismByImages verifies that the
##           images define a homomorphism; since the standard generators of
##           P2 generate P2 and |P1| = |P2|, it is an isomorphism), and the
##           randomised call is repeated at most nsgi_SL2Tries times.
##
BindGlobal( "nsgi_SL2Tries", 10 );

BindGlobal( "nsgi_SL2StandardGenerators", function( P, p )
    local slcr, i, d;
    if not IsBoundGlobal( "SLCR" ) then
        return fail;
    fi;
    slcr := ValueGlobal( "SLCR" );
    if not IsRecord( slcr ) or not IsBound( slcr.SL2DataStructure ) then
        return fail;
    fi;
    for i in [ 1 .. nsgi_SL2Tries ] do
        d := slcr.SL2DataStructure( P, p, 1 );
        if IsRecord( d ) and IsBound( d.gens ) then
            return List( d.gens, x -> x[1] );
        fi;
    od;
    return fail;
end );

BindGlobal( "nsgi_IsomorphismPerfect", function( P1, P2 )
    local p, std, h;
    p := nsgi_SL2Prime( Size( P1 ) );
    if p <> fail then
        std := List( [ P1, P2 ], P -> nsgi_SL2StandardGenerators( P, p ) );
        if not fail in std then
            h := GroupHomomorphismByImages( P1, P2, std[1], std[2] );
            if h <> fail then
                return h;
            fi;
        fi;
    fi;
    return IsomorphismGroups( P1, P2 );
end );


#############################################################################
##  input:   non-solvable groups G1 and G2
##  output:  an isomorphism G1 -> G2, false if G1 and G2 are not isomorphic,
##           or fail (unsupported) if the perfect residua are isomorphic but
##           do not lie in \mathcal{P}
##  comment: the comments "line k" refer to Algorithm 1 and its constructive
##           version (Lemma 5.2).
##           If a perfect residuum cannot
##           be identified (Section 4), or is identified but has no entry in
##           nsgi_PerfectDatabase and is not PSL(2,p) or SL(2,p), then lines
##           4 and 5 are decided with IsomorphismGroups and AutomorphismGroup
##           (slow fallback branch)
##
InstallGlobalFunction( IsomorphismNonsolvableGroups_inP, function( G1, G2 )
    local perm, G, P, id, A, nice, inn, o, C, Zp, k, F, sigma, pi, x, y, z, h, r, m,
          g, gens, psi, iso;
    if IsSolvableGroup( G1 ) or IsSolvableGroup( G2 ) then
        Error( "IsomorphismNonsolvableGroups_inP: the groups must be non-solvable" );
    fi;

    # line 1
    if Size( G1 ) <> Size( G2 ) then return false;  fi;

    # line 2
    perm := List( [ G1, G2 ], IsomorphismPermGroup );
    G := List( perm, Image );
    P := List( G, PerfectResiduum );

    # part of line 5: residua of different orders are not isomorphic
    if Size( P[1] ) <> Size( P[2] ) then return false; fi;

    # line 3
    id := List( P, nsgi_IdPerfect );
    pi := fail;
    # an identified residuum without database entry that is not PSL(2,p)
    # or SL(2,p) is treated like a residuum that cannot be identified
    # (perfect_db.gi has an entry for every group in PerfectIdRange(),
    # except for the orders 245760, 344064, 491520, 688128, 983040, 1376256 and 1966080)
    if not fail in id and id[1] = id[2] and nsgi_IdInClassP( id[1] ) = fail then
        id := [ fail, fail ];
    fi;
    if fail in id then
        Display( "warning: fallback branch, likely to be slow" );

        # line 5, with an isomorphism pi': P1 -> P2 (used below); to detect
        # quickly that there is none, IsomorphismGroups first compares orders
        # and, unless P1 is simple (IsomorphismSimpleGroups), the element
        # orders and sizes of conjugacy classes
        pi := IsomorphismGroups( P[1], P[2] );
        if pi = fail then return false; fi;

        # line 4; Definition 1.1 via A = Aut(P1): if |Out(P1)| = 2 and t is an outer
        # involution, then A = Inn(P1) C_A(t), so the A-class of t is its
        # Inn(P1)-class; thus we need exactly one A-class of outer involutions
        A := AutomorphismGroup( P[1] );
        nice := NiceMonomorphism( A );
        inn := Image( nice, InnerAutomorphismsAutomorphismGroup( A ) );
        o := Size( A ) / Size( inn );
        if Size( Centre( P[1] ) ) > 2 or o > 2 or
           ( o = 2 and Number( ConjugacyClasses( Image( nice ) ),
                 c -> Order( Representative( c ) ) = 2 and not Representative( c ) in inn ) <> 1 ) then
            return fail;
        fi;
    else
        # line 5
        if id[1] <> id[2] then return false; fi;

        # line 4; as in IsIsomorphicNonsolvableGroups_inP
        if nsgi_IdInClassP( id[1] ) <> true then return fail; fi;
    fi;

    # line 6; [G : PC] = |G| |Z(P)| / ( |P| |C| ), since P meet C = Z(P) (Lemma 2.1)
    C := List( [ 1, 2 ], i -> Centralizer( G[i], P[i] ) );
    Zp := List( P, Centre );
    k := List( [ 1, 2 ],
               i -> Size( G[i] ) * Size( Zp[i] ) / ( Size( P[i] ) * Size( C[i] ) ) );

    # line 7
    if k[1] <> k[2] then
        return false;
    fi;

    # line 8
    F := List( [ 1, 2 ], i -> nsgi_SupplementFlag( G[i], P[i], C[i], Zp[i] ) );

    # line 9, constructive: an isomorphism sigma: S1 -> S2 of supplement flags
    sigma := nsgi_IsomorphismFlags( F[1], F[2] );
    if sigma = fail then return false; fi;
    sigma := F[1].iso * sigma * InverseGeneralMapping( F[2].iso );

    # an isomorphism pi': P1 -> P2 (unless found in the fallback branch)
    if pi = fail then
        pi := nsgi_IsomorphismPerfect( P[1], P[2] );
    fi;

    # if G1 > P1C1: find g in G2 with phi2(g y g^-1) = tau, where y = sigma(x)
    # and tau = pi' phi1(x) pi'^-1, and replace pi' by p -> pi'(p)^g.  Since
    # C2 = ker phi2, this is a conjugacy problem in G2/C2 = Aut(P2).  First,
    # z = y w with w in P2 induces tau, since tau phi2(y)^-1 is inner.  Then
    # the dihedral trick: phi2(y^h) and phi2(z) are involutions, so if
    # r = y^h z has odd order m modulo C2, then y^(h r^k) = z modulo C2 for
    # k = (m+1)/2; this happens with positive probability for random h in P2
    if F[1].x <> fail then
        x := F[1].x;
        y := Image( sigma, x );
        gens := SmallGeneratingSet( P[2] );
        z := y * RepresentativeAction( P[2], List( gens, q -> q^y ),
                 List( gens, q -> Image( pi, PreImagesRepresentative( pi, q )^x ) ),
                 OnTuples );
        repeat
            h := Random( P[2] );
            r := y^h * z;
            m := First( DivisorsInt( Order( r ) ), d -> ForAll( gens, q -> q^( r^d ) = q ) );
        until IsOddInt( m );
        g := ( h * r^( ( m + 1 ) / 2 ) )^-1;
        gens := GeneratorsOfGroup( P[1] );
        pi := GroupHomomorphismByImagesNC( P[1], P[2], gens,
                                           List( gens, q -> Image( pi, q )^g ) );
    fi;

    # Lemma 5.2: psi(sp) = sigma(s) pi(p)
    gens := [ GeneratorsOfGroup( Source( F[1].iso ) ), GeneratorsOfGroup( P[1] ) ];
    psi := GroupHomomorphismByImagesNC( G[1], G[2], Concatenation( gens ),
               Concatenation( List( gens[1], s -> Image( sigma, s ) ),
                              List( gens[2], q -> Image( pi, q ) ) ) );
    SetIsBijective( psi, true );
    iso := perm[1] * psi * InverseGeneralMapping( perm[2] );
    if not HasIsBijective( iso ) then
        SetIsBijective( iso, true );
    fi;
    return iso;
end );
