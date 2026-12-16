#############################################################################
##
##  supplement.gi                                      nonsolvgrpiso package
##
##  Hybrid groups defined by permutation groups: solvable supplements to the
##  perfect residuum, and IsomorphismHybridGroup.
##
##  Results with the prefix [AD] are in C. Archer and H. Dietrich,
##  "Supplement flags and isomorphisms of non-solvable groups".
##
##  Developed with the assistance of Claude (Claude Code)
##
#############################################################################
##
##  Notation: G is a non-solvable permutation group with perfect residuum P,
##  C = C_G(P) and Z = Z(P), and phi: G -> Aut(P) is the conjugation action.
##  If A <= Aut(P) and phi(G) = Inn(P) (A meet phi(G)), then the preimage
##  S = { g in G : phi(g) in A } is a supplement to P in G, that is, G = PS.
##  It contains C, and if A meet Inn(P) = 1, then S meet P = Z, and S is
##  solvable, see [AD, Proposition 2.2].
##
##  The functions nsgi_Supplement... return a record with components
##    S     a solvable supplement to P in G
##    U     the intersection of S and P
##    info  the options of IsomorphismHybridGroup that describe the method
##  or a string that describes why the method cannot be applied.
##
#############################################################################


#############################################################################
#############################################################################
##
##  Supplements
##
#############################################################################
#############################################################################


#############################################################################
##  input:   a perfect group P
##  output:  true if P lies in the class \mathcal{P} of [AD], false if not, and
##           fail if this is not known
##  comment: PSL(2,p) and SL(2,p) with p > 3 lie in \mathcal{P}, and they are the
##           only perfect groups of order n = p(p^2-1)/2 and n = p(p^2-1).  Since
##           (p-1)^3 <= p(p^2-1) < p^3, the prime p can be computed as a cube
##           root.  All other groups are identified with PerfectId, unless the
##           database has no entries for the order of P, see nsgi_IdInClassP.
##
BindGlobal( "nsgi_IsInClassP", function( P )
    local n, m, p, id;
    n := Size( P );
    for m in [ n, 2 * n ] do
        p := RootInt( m, 3 ) + 1;
        if p > 3 and m = p * ( p^2 - 1 ) and IsPrimeInt( p ) then
            return true;
        fi;
    od;
    if nsgi_PerfectDbEntry( [ n, 1 ] ) = fail then
        return fail;
    fi;
    id := PerfectId( P, rec( IsPerfect := true ) );
    if id = fail then
        return fail;
    fi;
    return nsgi_IdInClassP( id );
end );


#############################################################################
##  input:   G and P, where P lies in the class \mathcal{P} of [AD]
##  output:  the supplement S = C if G = PC, and S = <C, x> otherwise, where
##           x in G \ PC with x^2 in C; here A = 1 and A = <phi(x)>, respectively,
##           where phi(x) is an outer involution
##  comment: If G > PC, then [G:PC] = 2, such elements x exist, and S does not
##           depend on the choice of x, up to conjugation by elements of P, see
##           [AD, Lemma 3.2].  We take x = y^m for random y in G, where
##           |y| = 2^e m with m odd, as in nsgi_SupplementFlag.
##
BindGlobal( "nsgi_SupplementInP", function( G, P )
    local C, PC, S, y, o, x;
    C := Centralizer( G, P );
    PC := ClosureGroup( C, P );
    S := C;
    if Size( PC ) < Size( G ) then
        repeat
            y := Random( G );
            o := Order( y );
            x := y^( o / 2^PValuation( o, 2 ) );
        until not x in PC and x^2 in C;
        S := ClosureGroup( C, x );
    fi;
    return rec( S := S, U := Centre( P ), info := rec( Method := "inP" ) );
end );


#############################################################################
##  input:   P and a list r of primes
##  output:  a record with components
##             primes  the list r, followed by the other prime divisors of |P|
##             Q, U    let U_0 = P; for j = 1, 2, ..., let Q_j be a Sylow
##                     subgroup of U_{j-1} for the j-th prime in primes, and
##                     U_j = N_{U_{j-1}}(Q_j); then Q is the list of those Q_j
##                     that are not normal in U_{j-1}, and U is the last U_j
##  comment: U is nilpotent, since U_j and its subgroups have normal Sylow
##           subgroups for the first j primes
##
BindGlobal( "nsgi_SylowChain", function( P, r )
    local primes, U, Qs, p, Q, N;
    primes := Concatenation( r, Filtered( PrimeDivisors( Size( P ) ), p -> not p in r ) );
    U := P;
    Qs := [];
    for p in primes do
        if Size( U ) mod p = 0 then
            Q := SylowSubgroup( U, p );
            N := Normalizer( U, Q );
            if Size( N ) < Size( U ) then
                Add( Qs, Q );
                U := N;
            fi;
        fi;
    od;
    return rec( primes := primes, Q := Qs, U := U );
end );


#############################################################################
##
#A  nsgi_OptimalSylowChain( <P> )
##
##  A record as returned by nsgi_SylowChain, for an ordering of the prime
##  divisors of |P| such that |U| is as small as possible.
##
##  The orderings are considered lexicographically, and the first one with the
##  smallest |U| is chosen; since |U| only depends on the isomorphism type of P
##  and on the ordering, so does the result.  If U_j = U_{j-1} for a prime, then
##  its position does not matter, so we only have to consider primes for which
##  U_j < U_{j-1}; this reduces the number of cases considerably.  The search
##  stops if U = Z(P), because every U_j contains Z(P).
##
DeclareAttribute( "nsgi_OptimalSylowChain", IsGroup );

InstallMethod( nsgi_OptimalSylowChain, "for a perfect group", [ IsGroup ],
function( P )
    local divs, min, best, search;
    divs := PrimeDivisors( Size( P ) );
    min := Size( Centre( P ) );
    best := fail;
    search := function( U, primes, Qs )
        local last, p, Q, N;
        last := true;
        for p in Difference( divs, primes ) do
            if best <> fail and Size( best.U ) = min then
                return;
            fi;
            if Size( U ) mod p = 0 then
                Q := SylowSubgroup( U, p );
                N := Normalizer( U, Q );
                if Size( N ) < Size( U ) then
                    last := false;
                    search( N, Concatenation( primes, [ p ] ), Concatenation( Qs, [ Q ] ) );
                fi;
            fi;
        od;
        if last and ( best = fail or Size( U ) < Size( best.U ) ) then
            best := rec( primes := primes, Q := Qs, U := U );
        fi;
    end;
    search( P, [], [] );
    best.primes := Concatenation( best.primes, Difference( divs, best.primes ) );
    return best;
end );


#############################################################################
##  input:   G and P, and a list r of primes, or r = fail
##  output:  the supplement S obtained from the subgroups Q_j of P defined by
##           nsgi_SylowChain (or nsgi_OptimalSylowChain if r = fail) as follows:
##           S_0 = G, S_j = N_{S_{j-1}}(Q_j), and S is the last S_j
##  comment: by the Frattini argument, every S_j is a supplement to P with
##           S_j meet P = U_j; if Q_j is normal in U_{j-1}, then it is normal in
##           S_{j-1}, so S_j = S_{j-1}.  For a given sequence of primes, S is
##           unique up to conjugation by elements of P.
##
BindGlobal( "nsgi_SupplementSylow", function( G, P, r )
    local chain, S, Q;
    if r = fail then
        chain := nsgi_OptimalSylowChain( P );
    else
        chain := nsgi_SylowChain( P, r );
    fi;
    S := G;
    for Q in chain.Q do
        S := Normalizer( S, Q );
    od;
    return rec( S := S, U := chain.U,
                info := rec( Method := "sylow", Primes := chain.primes ) );
end );


#############################################################################
##  input:   G and P, and a subgroup S of G
##  output:  the given supplement S, if S is a solvable supplement to P in G
##
BindGlobal( "nsgi_SupplementGiven", function( G, P, S )
    local U;
    if not ( IsGroup( S ) and IsSubset( G, S ) ) then
        return "the given supplement must be a subgroup of <G>";
    fi;
    U := Intersection( S, P );
    if Size( S ) * Size( P ) <> Size( G ) * Size( U ) then
        return "the given subgroup is not a supplement to the perfect residuum of <G>";
    elif not IsSolvableGroup( S ) then
        return "the given supplement must be solvable";
    fi;
    return rec( S := S, U := U,
                info := rec( Method := "supplement", Supplement := S ) );
end );


#############################################################################
##  input:   G and P, and a record opt with component Method (or no component)
##  output:  a record as described at the beginning of this file, or a string
##  comment: the default is the method "inP" if P is known to lie in the class
##           \mathcal{P}, and the method "sylow" otherwise
##
BindGlobal( "nsgi_Supplement", function( G, P, opt )
    local method, inP;
    method := "default";
    if IsBound( opt.Method ) then
        method := opt.Method;
    fi;
    if method = "supplement" then
        return nsgi_SupplementGiven( G, P, opt.Supplement );
    elif method = "sylow" and IsBound( opt.Primes ) then
        return nsgi_SupplementSylow( G, P, opt.Primes );
    elif method = "sylow" then
        return nsgi_SupplementSylow( G, P, fail );
    fi;
    inP := nsgi_IsInClassP( P );
    if inP = true then
        return nsgi_SupplementInP( G, P );
    elif method = "default" then
        return nsgi_SupplementSylow( G, P, fail );
    elif inP = false then
        return "the perfect residuum of <G> does not lie in the class P";
    fi;
    return "it is not known whether the perfect residuum of <G> lies in the class P";
end );


#############################################################################
#############################################################################
##
##  Reduction of the degree
##
#############################################################################
#############################################################################


#############################################################################
##  input:   G and P
##  output:  fail, or a function red that maps the elements of G to
##           permutations of fewer points, which defines a homomorphism whose
##           restriction to P is injective
##  comment: red describes the action of G on a list of pairwise disjoint
##           blocks; we start with the G-orbits, remove those that are not
##           required to make the action of P faithful, and then replace the
##           blocks by larger ones, as long as the action of P is faithful
##
BindGlobal( "nsgi_ReducedAction", function( G, P )
    local gensG, gensP, action, faithful, sets, j, new, found, red, perms, blks, B;
    gensG := GeneratorsOfGroup( G );
    gensP := GeneratorsOfGroup( P );

    # sets is a list of G-invariant sets of blocks; the action on their union
    action := function( sets )
        local blocks, reps, nr, j, x;
        blocks := Concatenation( sets );
        reps := List( blocks, b -> b[1] );
        nr := [];
        for j in [ 1 .. Length( blocks ) ] do
            for x in blocks[j] do
                nr[x] := j;
            od;
        od;
        return g -> PermList( nr{ OnTuples( reps, g ) } );
    end;
    faithful := function( sets )
        return not IsEmpty( sets ) and
               Size( Group( List( gensP, action( sets ) ), () ) ) = Size( P );
    end;

    # choose G-orbits: one orbit if possible, or a minimal set of orbits
    sets := List( Orbits( G, MovedPoints( G ) ), o -> List( o, x -> [ x ] ) );
    SortBy( sets, Length );
    j := First( [ 1 .. Length( sets ) ], j -> faithful( [ sets[j] ] ) );
    if j <> fail then
        sets := [ sets[j] ];
    else
        for j in Reversed( [ 1 .. Length( sets ) ] ) do
            new := sets{ Difference( [ 1 .. Length( sets ) ], [ j ] ) };
            if faithful( new ) then
                sets := new;
            fi;
        od;
    fi;

    # merge blocks
    for j in [ 1 .. Length( sets ) ] do
        repeat
            found := false;
            red := action( [ sets[j] ] );
            perms := List( gensG, red );
            for B in RepresentativesMinimalBlocks( Group( perms, () ),
                                                   [ 1 .. Length( sets[j] ) ] ) do
                if not found and Length( B ) < Length( sets[j] ) then
                    blks := Orbit( Group( perms, () ), Set( B ), OnSets );
                    new := ShallowCopy( sets );
                    new[j] := List( blks, b -> Concatenation( sets[j]{ b } ) );
                    if faithful( new ) then
                        sets := new;
                        found := true;
                    fi;
                fi;
            od;
        until not found;
    od;

    if Sum( sets, Length ) >= LargestMovedPoint( P ) then
        return fail;
    fi;
    return action( sets );
end );


#############################################################################
#############################################################################
##
##  The hybrid group defined by a supplement
##
#############################################################################
#############################################################################


#############################################################################
##  input:   G and P, a solvable supplement S to P in G, U = S meet P, and a
##           Boolean reduce
##  output:  an isomorphism from G onto the hybrid group defined by P and S; if
##           reduce is true, then P is replaced by its image under
##           nsgi_ReducedAction, if this is not fail
##  comment: Let (g_1,...,g_i) be a pcgs of G modulo P.  We choose y_1,...,y_i
##           in S such that y_k lies in g_k P, and a pcgs (z_1,...,z_l) of U.
##           Then (y_1,...,y_i,z_1,...,z_l) is a pcgs of S, and the hybrid group
##           is defined by the corresponding pc presentation of S, where alpha
##           is given by conjugation with y_1,...,y_i,z_1,...,z_l.
##           For g in G, let e be the exponent vector of gP; it is the same for
##           (g_1,...,g_i) and (y_1,...,y_i).  Then g = cp with c = y^e and p in
##           P, and g corresponds to (h,p), where h in T has exponents e.
##           All permutations in the hybrid group are images under a homomorphism
##           red that is injective on P: the reduced action, or the restriction to
##           the points of P if G moves further points (so red(p) = p for p in P),
##           or the identity.  The permutation stored in (h,p) is always red(c),
##           also for products and inverses of elements; so if red is the
##           identity, then g = cp can easily be computed from (h,p).
##
BindGlobal( "nsgi_HybridGroupFromSupplement", function( G, P, S, U, reduce )
    local mp, i, Q, pcgsQ, modU, y, pcgsU, z, n, l, ro, yword, F, coll, wordS,
          wordU, k, m, T, pcgsT, red, back, exact, PP, c, H, fam, zeros, iso, inv;

    # the elements y_k: the exponents of g_k with respect to the images of a pcgs
    # of S modulo U in the pc group Q isomorphic to G/P
    mp := ModuloPcgs( G, P );
    i := Length( mp );
    y := [];
    if i > 0 then
        Q := PcGroupWithPcgs( mp );
        modU := AsList( ModuloPcgs( S, U ) );
        pcgsQ := PcgsByPcSequenceNC( FamilyObj( One( Q ) ), List( modU,
            s -> PcElementByExponentsNC( FamilyPcgs( Q ), ExponentsOfPcElement( mp, s ) ) ) );
        y := List( FamilyPcgs( Q ), function( q )
            local e;
            e := ExponentsOfPcElement( pcgsQ, q );
            return Product( [ 1 .. i ], j -> modU[j]^e[j], () );
        end );
        pcgsQ := FamilyPcgs( Q );
    fi;
    pcgsU := Pcgs( U );
    z := AsList( pcgsU );
    l := Length( z );
    n := i + l;
    ro := Concatenation( RelativeOrders( mp ), RelativeOrders( pcgsU ) );

    # the product of the a[k]^e[k] with k = 1,...,i
    yword := function( a, e )
        local c, k;
        c := ();
        for k in [ 1 .. i ] do
            if e[k] <> 0 then
                c := c * a[k]^e[k];
            fi;
        od;
        return c;
    end;

    # the pc presentation of S: wordU(e) is the word z^e, and wordS(e,s) is the word
    # for s in S, where e is the exponent vector of sP, computed in Q
    F := FreeGroup( IsSyllableWordsFamily, n );
    wordU := e -> ObjByExtRep( ElementsFamily( FamilyObj( F ) ), Concatenation(
        List( Filtered( [ 1 .. l ], k -> e[k] <> 0 ), k -> [ i + k, e[k] ] ) ) );
    wordS := { e, s } -> ObjByExtRep( ElementsFamily( FamilyObj( F ) ), Concatenation(
        List( Filtered( [ 1 .. i ], k -> e[k] <> 0 ), k -> [ k, e[k] ] ) ) )
        * wordU( ExponentsOfPcElement( pcgsU, yword( y, e )^-1 * s ) );
    coll := SingleCollector( F, ro );
    for k in [ 1 .. i ] do
        SetPower( coll, k, wordS( ExponentsOfRelativePower( pcgsQ, k ), y[k]^ro[k] ) );
        for m in [ k + 1 .. i ] do
            SetConjugate( coll, m, k,
                wordS( ExponentsOfConjugate( pcgsQ, m, k ), y[m]^y[k] ) );
        od;
        for m in [ 1 .. l ] do
            SetConjugate( coll, i + m, k,
                wordU( ExponentsOfPcElement( pcgsU, z[m]^y[k] ) ) );
        od;
    od;
    for k in [ 1 .. l ] do
        SetPower( coll, i + k, wordU( ExponentsOfRelativePower( pcgsU, k ) ) );
        for m in [ k + 1 .. l ] do
            SetConjugate( coll, i + m, i + k,
                wordU( ExponentsOfConjugate( pcgsU, m, k ) ) );
        od;
    od;
    T := GroupByRwsNC( coll );
    pcgsT := FamilyPcgs( T );

    # the homomorphism red, and the inverse of its restriction to P
    red := fail;
    if reduce then
        red := nsgi_ReducedAction( G, P );
    fi;
    exact := red = fail and NrMovedPoints( G ) = NrMovedPoints( P );
    PP := P;
    if exact then
        red := IdFunc;
        back := IdFunc;
    else
        back := fail;
        if red = fail then
            red := nsgi_RestrictionToPoints( P );
            back := IdFunc;
        fi;
        PP := GroupWithGenerators( List( GeneratorsOfGroup( P ), red ) );
        SetSize( PP, Size( P ) );
        SetIsPerfectGroup( PP, true );
        if back = fail then
            k := GroupHomomorphismByImagesNC( PP, P, GeneratorsOfGroup( PP ),
                                              GeneratorsOfGroup( P ) );
            SetIsBijective( k, true );
            back := p -> ImagesRepresentative( k, p );
        fi;
    fi;

    # the hybrid group
    c := List( Concatenation( y, z ), red );
    H := nsgi_NewHybridGroup( PP, T, i, c{ [ i + 1 .. n ] }, c, fail );
    fam := FamilyObj( One( H ) );
    if not exact then
        fam!.isoP := GroupHomomorphismByFunction( P, PP, red, back );
    fi;
    fam!.isoS := GroupHomomorphismByImagesNC( S, T, Concatenation( y, z ), AsList( pcgsT ) );
    SetIsBijective( fam!.isoS, true );

    # the isomorphism from G onto H and its inverse
    zeros := ListWithIdenticalEntries( l, 0 );
    iso := function( g )
        local e, d;
        e := ExponentsOfPcElement( mp, g );
        d := yword( c, e );
        return Objectify( fam!.type,
            [ PcElementByExponentsNC( pcgsT, Concatenation( e, zeros ) ),
              d^-1 * red( g ), d ] );
    end;
    if exact then
        inv := x -> x![3] * x![2];
    else
        inv := x -> yword( y, ExponentsOfPcElement( pcgsT, x![1] ) ) * back( x![2] );
    fi;
    fam!.isoperm := GroupHomomorphismByFunction( H, G, inv, iso );
    return GroupHomomorphismByFunction( G, H, iso, inv );
end );


#############################################################################
##  input:   the optional argument of IsomorphismHybridGroup
##  output:  an equivalent record where Method is bound if a method is specified,
##           or a string that describes why the argument is not valid
##
BindGlobal( "nsgi_HybridGroupOptions", function( opt )
    local res, data, c;
    if not IsRecord( opt ) then
        return "<opt> must be a record";
    fi;
    # the methods that require or admit a further component
    data := rec( Supplement := "supplement", Primes := "sylow" );
    res := ShallowCopy( opt );
    for c in RecNames( opt ) do
        if not c in [ "Method", "Supplement", "Primes", "ReduceDegree" ] then
            return Concatenation( "unknown component ", c, " in <opt>" );
        elif IsBound( data.(c) ) then
            if IsBound( res.Method ) and res.Method <> data.(c) then
                return Concatenation( "the component ", c, " requires the method \"",
                                      data.(c), "\"" );
            fi;
            res.Method := data.(c);
        fi;
    od;
    if IsBound( res.Method ) and not res.Method in [ "inP", "sylow", "supplement" ] then
        return "unknown method in <opt>";
    elif IsBound( res.Method ) and res.Method = "supplement" and
         not IsBound( res.Supplement ) then
        return "the method \"supplement\" requires the component Supplement";
    elif IsBound( res.Primes ) and not ( IsList( res.Primes ) and
         ForAll( res.Primes, p -> IsPosInt( p ) and IsPrimeInt( p ) ) and
         IsDuplicateFreeList( res.Primes ) ) then
        return "<opt>.Primes must be a list of distinct primes";
    elif IsBound( res.ReduceDegree ) and not IsBool( res.ReduceDegree ) then
        return "<opt>.ReduceDegree must be true or false";
    fi;
    return res;
end );


#############################################################################
##  input:   a non-solvable permutation group G, and optionally a record opt
##  output:  an isomorphism from G onto a hybrid group
##
InstallGlobalFunction( IsomorphismHybridGroup, function( arg )
    local G, opt, P, res, reduce, iso;
    if not Length( arg ) in [ 1, 2 ] then
        Error( "usage: IsomorphismHybridGroup( <G>[, <opt>] )" );
    fi;
    G := arg[1];
    if not IsPermGroup( G ) or IsSolvableGroup( G ) then
        Error( "IsomorphismHybridGroup: <G> must be a non-solvable permutation group" );
    fi;
    opt := rec();
    if Length( arg ) = 2 then
        opt := nsgi_HybridGroupOptions( arg[2] );
        if IsString( opt ) then
            Error( "IsomorphismHybridGroup: ", opt );
        fi;
    fi;

    P := PerfectResiduum( G );
    res := nsgi_Supplement( G, P, opt );
    if IsString( res ) then
        Error( "IsomorphismHybridGroup: ", res );
    fi;
    reduce := IsBound( opt.ReduceDegree ) and opt.ReduceDegree;
    iso := nsgi_HybridGroupFromSupplement( G, P, res.S, res.U, reduce );
    SetHybridGroupSupplementInfo( Range( iso ), res.info );
    return iso;
end );
