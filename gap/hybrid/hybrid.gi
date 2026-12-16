#############################################################################
##
##  hybrid.gi                                          nonsolvgrpiso package
##
##  Hybrid groups: the elements and their arithmetic, and the groups.
##
##  Developed with the assistance of Claude (Claude Code)
##
#############################################################################
##
##  Definition of the hybrid group H = Hyb(P,S,U,f,alpha):
##
##  P is a perfect permutation group, S is a pc group with pcgs
##  (s_1,...,s_n) and relative orders (r_1,...,r_n), and
##  U = <s_{i+1},...,s_n> is normal in S.  Every s in S can uniquely be
##  written as s = head(s) tail(s) with tail(s) in U and head(s) in the
##  transversal T = { s_1^e_1 ... s_i^e_i : 0 <= e_k < r_k }.  The
##  homomorphisms f: U -> P (injective) and alpha: S -> Aut(P) are
##  compatible, that is, alpha(u) is conjugation by f(u) for all u in U, and
##  f(u^s) = f(u)^alpha(s) for all u in U and s in S.  The group H has
##  underlying set T x P and multiplication
##
##      (h,p)(k,q) = ( head(hk), f(tail(hk)) p^alpha(k) q ).
##
##  The pcgs (s_1,...,s_n) is always the family pcgs of S, so head(s) is
##  obtained by truncating the exponent vector of s.
##
##  alpha is realised in one of two ways:
##  (conj)  by permutations c_1,...,c_n of the points of P such that
##          alpha(s_k) is conjugation by c_k, or
##  (auts)  by the automorphisms alpha(s_1),...,alpha(s_n), if such
##          permutations do not exist.
##
#############################################################################
##
##  The family fam of the elements of H has the following components:
##
##  P, S, U, f     as above; U is a subgroup of S, and f a homomorphism
##  pcgs           the family pcgs (s_1,...,s_n) of S
##  n, i           as above
##  relord         the relative orders (r_1,...,r_n)
##  Upos           the range [ i+1 .. n ]
##  imU            the list of the images f(s_k) for k in Upos
##  imUtab, Uwts   if U is small, the list of all images f(u) with u in U;
##                 the position of f(u) is 1 + e * Uwts, where e are the
##                 exponents of u for Upos; otherwise both are fail
##  conj           the list [ c_1,...,c_n ], or fail in case (auts)
##  auts           the list [ alpha(s_1),...,alpha(s_n) ], or fail in case
##                 (conj)
##  autpows        in case (auts): autpows[k][e] is alpha(s_k)^e, computed
##                 when it is needed, and autpows[k] = fail if alpha(s_k)
##                 is trivial
##  isoP, isoS     isomorphisms onto P and S from the groups that were used to
##                 construct H, if these are different from P and S
##  isoperm        an isomorphism from H onto a permutation group, or fail if
##                 none is known
##  size           the order |P| [S:U] of H
##  type           the type of the elements
##  group          the hybrid group H, that is, all elements of the family
##
##  The element (h,p) is the positional object [ h, p, c ] in case (conj),
##  where c is a permutation such that alpha(h) is conjugation by c, and
##  [ h, p ] in case (auts).  The entry c makes the multiplication faster; it
##  is only determined up to permutations that centralise P, so it must not
##  be used to compare elements.
##
#############################################################################


#############################################################################
#############################################################################
##
##  Elements
##
#############################################################################
#############################################################################


#############################################################################
##  input:   a family fam of hybrid group elements and s in S
##  output:  f(tail(s))
##
BindGlobal( "nsgi_HybridTail", function( fam, s )
    local e, u, k;
    e := ExponentsOfPcElement( fam!.pcgs, s, fam!.Upos );
    if fam!.imUtab <> fail then
        return fam!.imUtab[ 1 + e * fam!.Uwts ];
    fi;
    u := One( fam!.P );
    for k in [ 1 .. Length( e ) ] do
        if e[k] <> 0 then
            u := u * fam!.imU[k]^e[k];
        fi;
    od;
    return u;
end );


#############################################################################
##  input:   a family fam in case (conj) and h in S
##  output:  the permutation c_1^e_1 ... c_n^e_n, where (e_1,...,e_n) is the
##           exponent vector of h; conjugation with it is alpha(h)
##
BindGlobal( "nsgi_HybridConjugator", function( fam, h )
    local e, c, k;
    e := ExponentsOfPcElement( fam!.pcgs, h );
    c := One( fam!.P );
    for k in [ 1 .. fam!.n ] do
        if e[k] <> 0 then
            c := c * fam!.conj[k]^e[k];
        fi;
    od;
    return c;
end );


#############################################################################
##  input:   a family fam in case (auts), an index k, and 0 < e < r_k
##  output:  the automorphism alpha(s_k)^e
##
BindGlobal( "nsgi_HybridAutPower", function( fam, k, e )
    local pows, gens, imgs, j;
    pows := fam!.autpows[k];
    if not IsBound( pows[e] ) then
        gens := GeneratorsOfGroup( fam!.P );
        imgs := gens;
        for j in [ 1 .. e ] do
            imgs := List( imgs, p -> ImagesRepresentative( pows[1], p ) );
        od;
        pows[e] := GroupHomomorphismByImagesNC( fam!.P, fam!.P, gens, imgs );
        SetIsBijective( pows[e], true );
    fi;
    return pows[e];
end );


#############################################################################
##  input:   a family fam, p in P, and h in S
##  output:  p^alpha(h)
##  comment: in case (auts), the automorphisms alpha(s_k)^e_k are applied one
##           after the other, which avoids computing products of automorphisms
##
BindGlobal( "nsgi_HybridAct", function( fam, p, h )
    local e, k;
    if fam!.conj <> fail then
        return p^nsgi_HybridConjugator( fam, h );
    fi;
    e := ExponentsOfPcElement( fam!.pcgs, h );
    for k in [ 1 .. fam!.n ] do
        if e[k] <> 0 and fam!.autpows[k] <> fail then
            p := ImagesRepresentative( nsgi_HybridAutPower( fam, k, e[k] ), p );
        fi;
    od;
    return p;
end );


#############################################################################
##  input:   a family fam, h in the transversal T, and p in P
##  output:  the element (h,p)
##  comment: the arguments are not checked
##
BindGlobal( "nsgi_HybridElement", function( fam, h, p )
    if fam!.conj <> fail then
        return Objectify( fam!.type, [ h, p, nsgi_HybridConjugator( fam, h ) ] );
    fi;
    return Objectify( fam!.type, [ h, p ] );
end );


#############################################################################
##  input:   a family fam, s in S, and p in P
##  output:  the element (head(s), f(tail(s)) p), that is, the product of the
##           images of s and p in the hybrid group
##
BindGlobal( "nsgi_HybridElementSP", function( fam, s, p )
    local h;
    h := HeadPcElementByNumber( fam!.pcgs, s, fam!.i + 1 );
    if h <> s then
        p := nsgi_HybridTail( fam, s ) * p;
    fi;
    return nsgi_HybridElement( fam, h, p );
end );


#############################################################################
##
#M  \*( <x>, <y> )
##
##  Let x = (h,p) and y = (k,q), let h' = head(hk) and u = f(tail(hk)); then
##  xy = (h', u p^alpha(k) q).  If alpha(h) and alpha(k) are conjugation by c
##  and d, then alpha(h') is conjugation by c d u^-1.
##
InstallMethod( \*, "for two hybrid group elements", IsIdenticalObj,
    [ IsHybridGroupElementRep, IsHybridGroupElementRep ],
function( x, y )
    local fam, s, h, p, c, u;
    fam := FamilyObj( x );
    s := x![1] * y![1];
    if fam!.conj <> fail then
        p := x![2]^y![3] * y![2];
        c := x![3] * y![3];
        if fam!.i < fam!.n then
            h := HeadPcElementByNumber( fam!.pcgs, s, fam!.i + 1 );
            if h <> s then
                u := nsgi_HybridTail( fam, s );
                return Objectify( fam!.type, [ h, u * p, c / u ] );
            fi;
        fi;
        return Objectify( fam!.type, [ s, p, c ] );
    fi;
    p := nsgi_HybridAct( fam, x![2], y![1] ) * y![2];
    if fam!.i < fam!.n then
        h := HeadPcElementByNumber( fam!.pcgs, s, fam!.i + 1 );
        if h <> s then
            return Objectify( fam!.type, [ h, nsgi_HybridTail( fam, s ) * p ] );
        fi;
    fi;
    return Objectify( fam!.type, [ s, p ] );
end );


#############################################################################
##
#M  InverseOp( <x> )
##
##  Let x = (h,p), let h' = head(h^-1) and u = f(tail(h^-1)); then
##  x^-1 = p^-1 h^-1 = p^-1 h' u = (h', (p^-1)^alpha(h') u).  If alpha(h) is
##  conjugation by c, then alpha(h') is conjugation by c^-1 u^-1, hence
##  (p^-1)^alpha(h') u = u c p^-1 c^-1.
##
InstallMethod( InverseOp, "for a hybrid group element",
    [ IsHybridGroupElementRep ],
function( x )
    local fam, s, h, u, c;
    fam := FamilyObj( x );
    s := x![1]^-1;
    h := HeadPcElementByNumber( fam!.pcgs, s, fam!.i + 1 );
    u := One( fam!.P );
    if h <> s then
        u := nsgi_HybridTail( fam, s );
    fi;
    if fam!.conj <> fail then
        c := x![3];
        return Objectify( fam!.type, [ h, u * c / x![2] / c, ( u * c )^-1 ] );
    fi;
    return Objectify( fam!.type,
                      [ h, nsgi_HybridAct( fam, x![2]^-1, h ) * u ] );
end );


#############################################################################
##
#M  OneOp( <x> )
#M  \=( <x>, <y> )
#M  \<( <x>, <y> )
##
InstallMethod( OneOp, "for a hybrid group element",
    [ IsHybridGroupElementRep ], x -> One( FamilyObj( x ) ) );

InstallMethod( \=, "for two hybrid group elements", IsIdenticalObj,
    [ IsHybridGroupElementRep, IsHybridGroupElementRep ],
    { x, y } -> x![1] = y![1] and x![2] = y![2] );

InstallMethod( \<, "for two hybrid group elements", IsIdenticalObj,
    [ IsHybridGroupElementRep, IsHybridGroupElementRep ],
    { x, y } -> x![1] < y![1] or ( x![1] = y![1] and x![2] < y![2] ) );


#############################################################################
##
#M  Order( <x> )
##
##  If x = (h,p) and h <> 1 has depth k, then x has order r_k modulo the
##  subgroup of all (h',p') such that h' has depth greater than k.  Replacing
##  x by x^r_k, we reach an element of P after at most i steps.
##
InstallMethod( Order, "for a hybrid group element",
    [ IsHybridGroupElementRep ],
function( x )
    local fam, m, k;
    fam := FamilyObj( x );
    m := 1;
    k := DepthOfPcElement( fam!.pcgs, x![1] );
    while k <= fam!.i do
        m := m * fam!.relord[k];
        x := x^fam!.relord[k];
        k := DepthOfPcElement( fam!.pcgs, x![1] );
    od;
    return m * Order( x![2] );
end );


#############################################################################
##
#M  String( <x> )
#M  PrintObj( <x> )
##
##  The element is displayed as (h, p), where a trivial h is displayed as 1.
##
InstallMethod( String, "for a hybrid group element",
    [ IsHybridGroupElementRep ],
function( x )
    local h;
    h := "1";
    if not IsOne( x![1] ) then
        h := String( x![1] );
    fi;
    return Concatenation( "(", h, ", ", String( x![2] ), ")" );
end );

InstallMethod( PrintObj, "for a hybrid group element",
    [ IsHybridGroupElementRep ],
function( x )
    Print( String( x ) );
end );


#############################################################################
#############################################################################
##
##  Groups
##
#############################################################################
#############################################################################


#############################################################################
##  input:   a permutation group P
##  output:  a function that maps a permutation c that normalises P to its
##           restriction to the points moved by P
##  comment: c and its restriction induce the same automorphism of P.  The
##           products of large permutations are stored as large permutations,
##           even if they only move few points; here the result is constructed
##           as a permutation of degree at most LargestMovedPoint(P), such that
##           the arithmetic in hybrid groups only depends on P
##
BindGlobal( "nsgi_RestrictionToPoints", function( P )
    local pnts, range;
    pnts := MovedPoints( P );
    range := [ 1 .. Maximum( pnts ) ];
    if Length( pnts ) = Length( range ) then
        return c -> PermList( OnTuples( range, c ) );
    fi;
    return function( c )
        local l;
        l := ShallowCopy( range );
        l{ pnts } := OnTuples( pnts, c );
        return PermList( l );
    end;
end );


#############################################################################
##  comment: the list of all images f(u), u in U, is stored if |U| is at most
##           nsgi_HybridTableBound
##
BindGlobal( "nsgi_HybridTableBound", 256 );


#############################################################################
##  input:   a perfect permutation group P, a pc group S such that FamilyPcgs(S)
##           is a pcgs (s_1,...,s_n) of S with U = <s_{i+1},...,s_n>, the
##           index i, the list imU of the images f(s_k) for k = i+1,...,n, and
##           either the list conj of permutations c_1,...,c_n such that
##           alpha(s_k) is conjugation by c_k (and auts = fail), or the list
##           auts of the automorphisms alpha(s_1),...,alpha(s_n) (and
##           conj = fail)
##  output:  the hybrid group Hyb(P,S,U,f,alpha)
##  comment: the arguments are not checked; all constructors of hybrid groups
##           bring their input into this form and call this function
##
BindGlobal( "nsgi_NewHybridGroup", function( P, S, i, imU, conj, auts )
    local fam, n, k, gens, H;
    fam := NewFamily( "HybridGroupElementsFamily", IsHybridGroupElement );
    fam!.P := P;
    fam!.S := S;
    fam!.pcgs := FamilyPcgs( S );
    n := Length( fam!.pcgs );
    fam!.n := n;
    fam!.i := i;
    fam!.relord := RelativeOrders( fam!.pcgs );
    fam!.Upos := [ i + 1 .. n ];
    fam!.isoP := IdentityMapping( P );
    fam!.isoS := IdentityMapping( S );
    fam!.isoperm := fail;
    fam!.U := SubgroupNC( S, fam!.pcgs{ fam!.Upos } );
    SetSize( fam!.U, Product( fam!.relord{ fam!.Upos } ) );
    fam!.imU := imU;
    fam!.f := GroupHomomorphismByImagesNC( fam!.U, P, fam!.pcgs{ fam!.Upos }, imU );
    SetIsInjective( fam!.f, true );

    # the images f(u), ordered such that the last exponent runs fastest
    fam!.imUtab := fail;
    fam!.Uwts := fail;
    if Size( fam!.U ) <= nsgi_HybridTableBound then
        fam!.imUtab := [ One( P ) ];
        fam!.Uwts := [];
        for k in Reversed( [ 1 .. n - i ] ) do
            fam!.Uwts[k] := Length( fam!.imUtab );
            fam!.imUtab := Concatenation( List( [ 0 .. fam!.relord[i+k] - 1 ],
                               e -> List( fam!.imUtab, u -> imU[k]^e * u ) ) );
        od;
    fi;

    fam!.conj := conj;
    fam!.auts := auts;
    if conj = fail then
        fam!.autpows := List( auts, function( a )
            if ForAll( GeneratorsOfGroup( P ), p -> ImagesRepresentative( a, p ) = p ) then
                return fail;
            fi;
            return [ a ];
        end );
    fi;

    fam!.size := Size( P ) * Product( fam!.relord{ [ 1 .. i ] } );
    fam!.type := NewType( fam, IsHybridGroupElementRep );
    SetOne( fam, nsgi_HybridElement( fam, One( S ), One( P ) ) );

    gens := Concatenation(
        List( [ 1 .. i ], k -> nsgi_HybridElement( fam, fam!.pcgs[k], One( P ) ) ),
        List( GeneratorsOfGroup( P ), p -> nsgi_HybridElement( fam, One( S ), p ) ) );
    H := GroupWithGenerators( gens, One( fam ) );
    SetSize( H, fam!.size );
    fam!.group := H;
    return H;
end );


#############################################################################
##  input:   a group H of hybrid group elements
##  output:  true if H consists of all elements of its family, that is, if H
##           is a hybrid group and not a proper subgroup of one
##
BindGlobal( "nsgi_IsFullHybridGroup", function( H )
    local fam;
    fam := FamilyObj( One( H ) );
    return IsIdenticalObj( H, fam!.group ) or Size( H ) = fam!.size;
end );


#############################################################################
##
#M  \in( <x>, <H> )
#M  Random( <rs>, <H> )
##
##  These methods are for hybrid groups; for proper subgroups, they call the
##  next method.
##
InstallMethod( \in, "for a hybrid group element and a hybrid group",
    IsElmsColls, [ IsHybridGroupElementRep, IsHybridGroup and HasSize ],
function( x, H )
    if nsgi_IsFullHybridGroup( H ) then
        return true;
    fi;
    TryNextMethod();
end );

InstallMethodWithRandomSource( Random,
    "for a random source and a hybrid group",
    [ IsRandomSource, IsHybridGroup and HasSize ],
function( rs, H )
    local fam, e;
    if not nsgi_IsFullHybridGroup( H ) then
        TryNextMethod();
    fi;
    fam := FamilyObj( One( H ) );
    e := ListWithIdenticalEntries( fam!.n, 0 );
    e{ [ 1 .. fam!.i ] } := List( fam!.relord{ [ 1 .. fam!.i ] },
                                  r -> Random( rs, 0, r - 1 ) );
    return nsgi_HybridElement( fam, PcElementByExponentsNC( fam!.pcgs, e ),
                               Random( rs, fam!.P ) );
end );


#############################################################################
##
#M  ViewString( <H> )
##
##  The rank makes sure that this method is used instead of the methods of the
##  GAP library for groups with known generators and known size.
##
InstallMethod( ViewString, "for a hybrid group", [ IsHybridGroup ],
    {} -> RankFilter( HasGeneratorsOfMagmaWithInverses and HasSize ),
function( H )
    local str;
    str := "<hybrid group";
    if not IsIdenticalObj( H, FamilyObj( One( H ) )!.group ) then
        str := "<subgroup of a hybrid group";
    fi;
    if HasSize( H ) then
        Append( str, Concatenation( " of size ", String( Size( H ) ) ) );
    fi;
    if HasGeneratorsOfGroup( H ) then
        Append( str, Concatenation( " with ",
            Pluralize( Length( GeneratorsOfGroup( H ) ), "generator" ) ) );
    fi;
    return Concatenation( str, ">" );
end );


#############################################################################
#############################################################################
##
##  Construction from abstract data
##
#############################################################################
#############################################################################


#############################################################################
##  input:   a solvable group S such that Pcgs(S) has prime relative orders,
##           and a normal subgroup U of S
##  output:  a record with an isomorphism iso: S -> T onto a pc group T and
##           an index i, such that FamilyPcgs(T) = (t_1,...,t_n) is a pcgs of
##           T with prime relative orders and iso(U) = <t_{i+1},...,t_n>
##  comment: iso is the identity if S already has this form
##
BindGlobal( "nsgi_PcGroupThroughU", function( S, U )
    local pcgs, i, modU, T;
    if IsPcGroup( S ) then
        pcgs := FamilyPcgs( S );
        i := Length( pcgs ) - Length( Pcgs( U ) );
        if Length( Pcgs( S ) ) = Length( pcgs ) and
           ForAll( GeneratorsOfGroup( U ), u -> DepthOfPcElement( pcgs, u ) > i ) then
            return rec( iso := IdentityMapping( S ), i := i );
        fi;
    fi;
    modU := AsList( ModuloPcgs( S, U ) );
    pcgs := Concatenation( modU, AsList( Pcgs( U ) ) );
    T := PcGroupWithPcgs( PcgsByPcSequence( FamilyObj( One( S ) ), pcgs ) );
    return rec( iso := GroupHomomorphismByImagesNC( S, T, pcgs, AsList( FamilyPcgs( T ) ) ),
                i := Length( modU ) );
end );


#############################################################################
##  input:   a permutation group P and an automorphism a of P
##  output:  a permutation c of the points moved by P such that a(p) = p^c for
##           all p in P, or fail if there is no such permutation
##  comment: such a permutation c maps every P-orbit to a P-orbit; if it maps
##           w to d, then the image of the stabiliser P_w under a is P_d, and c
##           maps w^p to d^a(p) for all p in P.  Conversely, if w runs over
##           representatives of the P-orbits, and the points d lie in pairwise
##           distinct orbits and satisfy a(P_w) = P_d, then this defines a
##           permutation c as required.  Two orbits that both contain a
##           suitable point d are equivalent, so it does not matter which one
##           is chosen.  If a is known to be conjugation by a permutation, then
##           this permutation is returned (it can move further points).
##
BindGlobal( "nsgi_PermInducingAut", function( P, a )
    local gens, imgs, pnts, orbs, used, img, orb, stab, j, d, x, y, k;
    if HasConjugatorOfConjugatorIsomorphism( a ) and
       IsPerm( ConjugatorOfConjugatorIsomorphism( a ) ) then
        return ConjugatorOfConjugatorIsomorphism( a );
    fi;
    gens := GeneratorsOfGroup( P );
    imgs := List( gens, p -> ImagesRepresentative( a, p ) );
    if gens = imgs then
        return One( P );
    fi;
    pnts := MovedPoints( P );
    orbs := Orbits( P, pnts );
    used := BlistList( [ 1 .. Length( orbs ) ], [] );
    img := [];
    for orb in orbs do
        # find d with a(P_w) = P_d, where w = orb[1]
        stab := List( GeneratorsOfGroup( Stabiliser( P, orb[1] ) ),
                      p -> ImagesRepresentative( a, p ) );
        d := fail;
        for j in [ 1 .. Length( orbs ) ] do
            if d = fail and not used[j] and Length( orbs[j] ) = Length( orb ) then
                d := First( orbs[j], x -> ForAll( stab, p -> x^p = x ) );
                if d <> fail then
                    used[j] := true;
                fi;
            fi;
        od;
        if d = fail then
            return fail;
        fi;
        # extend w -> d to the orbit of w
        img[ orb[1] ] := d;
        orb := [ orb[1] ];
        for x in orb do
            for k in [ 1 .. Length( gens ) ] do
                y := x^gens[k];
                if not IsBound( img[y] ) then
                    img[y] := img[x]^imgs[k];
                    Add( orb, y );
                fi;
            od;
        od;
    od;
    return MappingPermListList( pnts, img{ pnts } );
end );


#############################################################################
##  input:   the arguments of HybridGroup
##  output:  true, or a string that describes why the types of the arguments
##           are not as required
##
BindGlobal( "nsgi_CheckHybridArguments", function( P, S, U, f, alpha )
    if not IsPermGroup( P ) then
        return "<P> must be a permutation group";
    elif IsTrivial( P ) or not IsPerfectGroup( P ) then
        return "<P> must be a nontrivial perfect group";
    elif not ( IsGroup( S ) and IsFinite( S ) and IsSolvableGroup( S ) ) then
        return "<S> must be a finite solvable group";
    elif not IsPrimeOrdersPcgs( Pcgs( S ) ) then
        return "Pcgs(<S>) must have prime relative orders";
    elif not ( IsGroup( U ) and IsSubset( S, U ) and IsNormal( S, U ) ) then
        return "<U> must be a normal subgroup of <S>";
    elif not ( IsGroupHomomorphism( f ) and Source( f ) = U and
               ForAll( GeneratorsOfGroup( U ), u -> Image( f, u ) in P ) ) then
        return "<f> must be a homomorphism from <U> to <P>";
    elif IsList( alpha ) then
        if Length( alpha ) <> Length( Pcgs( S ) ) or not ForAll( alpha, IsPerm ) then
            return "<alpha> must contain one permutation for each element of Pcgs(<S>)";
        fi;
    elif not ( IsGroupHomomorphism( alpha ) and Source( alpha ) = S and
               ForAll( GeneratorsOfGroup( S ), function( s )
                   local a;
                   a := Image( alpha, s );
                   return IsGroupHomomorphism( a ) and Source( a ) = P and
                          IsBijective( a ) and Image( a ) = P;
               end ) ) then
        return "<alpha> must be a list, or a homomorphism from <S> to Aut(<P>)";
    fi;
    return true;
end );


#############################################################################
##  input:   P as in HybridGroup, the family pcgs (s_1,...,s_n) of S and the
##           index i as in nsgi_NewHybridGroup, the list imU of the images
##           f(s_k) for k = i+1,...,n, and a list acts such that alpha(s_k) is
##           the automorphism acts[k], or conjugation by the permutation acts[k]
##  output:  true if f and alpha satisfy the conditions in the definition of a
##           hybrid group, and otherwise a string that describes a condition
##           that does not hold
##  comment: the conditions are verified for the generators of P and the
##           elements s_k: a relation v = w of S is satisfied by alpha if v and
##           w have the same action on the generators of P.  It is sufficient to
##           consider the relations for s_k^r_k and s_l^s_k with k < l, where the
##           latter is tested as s_l s_k = s_k (s_l^s_k).  If the actions are
##           given by permutations, then we first test whether v and w are given
##           by the same permutation, which is much faster and usually the case.
##
BindGlobal( "nsgi_CheckHybridData", function( P, pcgs, i, imU, acts )
    local gens, n, ro, act, actword, wordU, word, same, powrel, conrel, k, l;
    gens := GeneratorsOfGroup( P );
    n := Length( pcgs );
    ro := RelativeOrders( pcgs );

    # images of the elements in list under alpha(s_k)^m
    act := function( list, k, m )
        local j;
        if IsPerm( acts[k] ) then
            return OnTuples( list, acts[k]^m );
        fi;
        for j in [ 1 .. m ] do
            list := List( list, p -> ImagesRepresentative( acts[k], p ) );
        od;
        return list;
    end;

    # images of the elements in list under alpha(s), where s has exponents e
    actword := function( list, e )
        local k;
        for k in [ 1 .. n ] do
            if e[k] <> 0 then
                list := act( list, k, e[k] );
            fi;
        od;
        return list;
    end;

    # the image f(u), where u in U has exponents e
    wordU := e -> Product( [ i + 1 .. n ], k -> imU[k-i]^e[k], One( P ) );

    # f is an injective homomorphism into P
    for k in [ i + 1 .. n ] do
        if imU[k-i]^ro[k] <> wordU( ExponentsOfRelativePower( pcgs, k ) ) or
           ForAny( [ k + 1 .. n ], l ->
               imU[l-i]^imU[k-i] <> wordU( ExponentsOfConjugate( pcgs, l, k ) ) ) then
            return "<f> is not a homomorphism";
        fi;
    od;
    if Size( SubgroupNC( P, imU ) ) <> Product( ro{ [ i + 1 .. n ] } ) then
        return "<f> is not injective";
    fi;

    # alpha(s_k) maps P to P
    for k in [ 1 .. n ] do
        if not ForAll( act( gens, k, 1 ), p -> p in P ) then
            return "<alpha> does not define automorphisms of <P>";
        fi;
    od;

    # alpha is a homomorphism: powrel(k) and conrel(l,k) test whether alpha
    # satisfies the relations for s_k^r_k and s_l^s_k
    if ForAll( acts, IsPerm ) then
        word := e -> Product( [ 1 .. n ], k -> acts[k]^e[k], One( P ) );
        same := { a, b } -> a = b or OnTuples( gens, a ) = OnTuples( gens, b );
        powrel := k -> same( acts[k]^ro[k],
                             word( ExponentsOfRelativePower( pcgs, k ) ) );
        conrel := { l, k } -> same( acts[l] * acts[k],
                          acts[k] * word( ExponentsOfConjugate( pcgs, l, k ) ) );
    else
        powrel := k -> act( gens, k, ro[k] ) =
                       actword( gens, ExponentsOfRelativePower( pcgs, k ) );
        conrel := { l, k } -> act( act( gens, l, 1 ), k, 1 ) =
                       actword( act( gens, k, 1 ), ExponentsOfConjugate( pcgs, l, k ) );
    fi;
    for k in [ 1 .. n ] do
        if not powrel( k ) or ForAny( [ k + 1 .. n ], l -> not conrel( l, k ) ) then
            return "<alpha> does not define a homomorphism from <S> to Aut(<P>)";
        fi;
    od;

    # alpha(u) is conjugation by f(u) for u in U
    for k in [ i + 1 .. n ] do
        if act( gens, k, 1 ) <> OnTuples( gens, imU[k-i] ) then
            return "alpha(u) is not conjugation by f(u) for all u in <U>";
        fi;
    od;

    # f(u^s) = f(u)^alpha(s); for s in U, this follows from the conditions above
    for k in [ 1 .. i ] do
        for l in [ i + 1 .. n ] do
            if act( [ imU[l-i] ], k, 1 ) <>
               [ wordU( ExponentsOfConjugate( pcgs, l, k ) ) ] then
                return "f(u^s) and f(u)^alpha(s) differ for some u in <U> and s in <S>";
            fi;
        od;
    od;
    return true;
end );


#############################################################################
##  input:   the arguments of HybridGroup, and a Boolean check
##  output:  the hybrid group Hyb(P,S,U,f,alpha); if check is true, then an
##           error is raised if the arguments do not define a hybrid group
##  comment: we replace S by a pc group as required by nsgi_NewHybridGroup, and
##           alpha by permutations if possible; for s_k in U, the permutation is
##           f(s_k)
##
BindGlobal( "nsgi_HybridGroup", function( P, S, U, f, alpha, check )
    local msg, pc, pcgs, n, i, gens, imU, acts, conj, auts, c, k, H;
    if check then
        msg := nsgi_CheckHybridArguments( P, S, U, f, alpha );
        if msg <> true then
            Error( "HybridGroup: ", msg );
        fi;
    fi;

    pc := nsgi_PcGroupThroughU( S, U );
    i := pc.i;
    pcgs := FamilyPcgs( Image( pc.iso ) );
    n := Length( pcgs );
    gens := List( pcgs, s -> PreImagesRepresentative( pc.iso, s ) );
    imU := List( gens{ [ i + 1 .. n ] }, u -> Image( f, u ) );
    if IsList( alpha ) then
        acts := List( gens, function( s )
            local e;
            e := ExponentsOfPcElement( Pcgs( S ), s );
            return Product( [ 1 .. Length( e ) ], j -> alpha[j]^e[j], One( P ) );
        end );
    else
        acts := List( gens, s -> Image( alpha, s ) );
    fi;

    if check then
        msg := nsgi_CheckHybridData( P, pcgs, i, imU, acts );
        if msg <> true then
            Error( "HybridGroup: ", msg );
        fi;
    fi;

    conj := [];
    for k in [ 1 .. i ] do
        c := acts[k];
        if not IsPerm( c ) then
            c := nsgi_PermInducingAut( P, c );
        fi;
        if c = fail then
            conj := fail;
            break;
        fi;
        conj[k] := c;
    od;
    auts := fail;
    if conj <> fail then
        conj := Concatenation( List( conj, nsgi_RestrictionToPoints( P ) ), imU );
    else
        gens := GeneratorsOfGroup( P );
        auts := List( acts{ [ 1 .. i ] }, a -> GroupHomomorphismByImagesNC( P, P, gens,
                    List( gens, p -> ImagesRepresentative( a, p ) ) ) );
        Append( auts, List( imU, u -> ConjugatorAutomorphismNC( P, u ) ) );
    fi;

    H := nsgi_NewHybridGroup( P, Image( pc.iso ), i, imU, conj, auts );
    FamilyObj( One( H ) )!.isoS := pc.iso;
    return H;
end );

InstallGlobalFunction( HybridGroup, { P, S, U, f, alpha } ->
    nsgi_HybridGroup( P, S, U, f, alpha, true ) );

InstallGlobalFunction( HybridGroupNC, { P, S, U, f, alpha } ->
    nsgi_HybridGroup( P, S, U, f, alpha, false ) );


#############################################################################
##  input:   a hybrid group H = Hyb(P,S,U,f,alpha), and nr = 1 or nr = 2
##  output:  the embedding P -> H, p -> (1,p) if nr = 1, and the embedding
##           S -> H, s -> (head(s), f(tail(s))) if nr = 2, where P and S are the
##           groups that were used to construct H, see isoP and isoS
##
InstallGlobalFunction( HybridGroupEmbedding, function( H, nr )
    local fam, src, fun, prefun, hom, img;
    if not ( IsHybridGroup( H ) and nsgi_IsFullHybridGroup( H ) ) then
        Error( "HybridGroupEmbedding: <H> must be a hybrid group, and not a ",
               "proper subgroup of a hybrid group" );
    elif not nr in [ 1, 2 ] then
        Error( "HybridGroupEmbedding: <nr> must be 1 or 2" );
    fi;
    fam := FamilyObj( One( H ) );
    if nr = 1 then
        src := Source( fam!.isoP );
        fun := p -> nsgi_HybridElement( fam, One( fam!.S ), Image( fam!.isoP, p ) );
        prefun := function( x )
            if IsOne( x![1] ) then
                return PreImagesRepresentative( fam!.isoP, x![2] );
            fi;
            return fail;
        end;
    else
        src := Source( fam!.isoS );
        fun := s -> nsgi_HybridElementSP( fam, Image( fam!.isoS, s ), One( fam!.P ) );
        prefun := function( x )
            if x![2] in Image( fam!.f ) then
                return PreImagesRepresentative( fam!.isoS,
                           x![1] * PreImagesRepresentative( fam!.f, x![2] ) );
            fi;
            return fail;
        end;
    fi;
    hom := GroupHomomorphismByFunction( src, H, fun, false, prefun );
    SetIsInjective( hom, true );
    img := SubgroupNC( H, List( GeneratorsOfGroup( src ), fun ) );
    SetSize( img, Size( src ) );
    SetImagesSource( hom, img );
    return hom;
end );
