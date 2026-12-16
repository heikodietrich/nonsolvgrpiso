#############################################################################
##
##  hybrid.tst                                         nonsolvgrpiso package
##
##  Tests of hybrid groups.  In the first part, the hybrid groups are built
##  with the internal function nsgi_NewHybridGroup, to test the arithmetic
##  independently of the constructors; the second part tests HybridGroup, and
##  the third part tests IsomorphismHybridGroup.
##
gap> START_TEST("hybrid.tst");

# FromSupplement(G, S, real): for a permutation group G with perfect residuum P
# and a solvable supplement S, a record with the hybrid group H defined by P and
# S, and the isomorphism toG: H -> G, (h,p) -> hp, as a function; alpha is given
# by conjugation with elements of S if real = "conj", and by automorphisms if
# real = "auts"
gap> FromSupplement := function( G, S, real )
>   local P, U, pcgs, T, i, conj, auts, H;
>   P := PerfectResiduum( G );
>   U := Intersection( S, P );
>   pcgs := Concatenation( AsList( ModuloPcgs( S, U ) ), AsList( Pcgs( U ) ) );
>   i := Length( pcgs ) - Length( Pcgs( U ) );
>   T := PcGroupWithPcgs( PcgsByPcSequence( FamilyObj( () ), pcgs ) );
>   conj := pcgs;
>   auts := fail;
>   if real = "auts" then
>     conj := fail;
>     auts := List( pcgs, s -> ConjugatorAutomorphism( P, s ) );
>   fi;
>   H := nsgi_NewHybridGroup( P, T, i, pcgs{[i+1..Length(pcgs)]}, conj, auts );
>   return rec( H := H, toG := x ->
>     Product( [1..i], k -> pcgs[k]^ExponentsOfPcElement( FamilyPcgs(T), x![1] )[k],
>              () ) * x![2] );
> end;;

# CheckArithmetic(H, toG): compares products, inverses, powers, orders and
# comparisons of random elements of H with those of their images in G, and
# checks the stored permutations c
gap> CheckArithmetic := function( H, toG )
>   local fam, j, x, y, P;
>   fam := FamilyObj( One( H ) );
>   P := fam!.P;
>   for j in [ 1 .. 100 ] do
>     x := Random( H );
>     y := Random( H );
>     if toG( x * y ) <> toG( x ) * toG( y ) or toG( x^-1 ) <> toG( x )^-1
>        or not IsOne( x * x^-1 ) or x^3 <> x * x * x
>        or Order( x ) <> Order( toG( x ) )
>        or ( x = y ) <> ( toG( x ) = toG( y ) ) or x < x
>        or ( x <> y and ( x < y ) = ( y < x ) ) or not x * y in H then
>       return false;
>     fi;
>     y := x * y^-1 * x;
>     if fam!.conj <> fail and ForAny( GeneratorsOfGroup( P ), p ->
>          p^y![3] <> nsgi_HybridAct( fam, p, y![1] ) ) then
>       return false;
>     fi;
>   od;
>   return true;
> end;;

# supplements obtained as iterated normalisers of Sylow subgroups
gap> SylowSupplement := function( G, r )
>   local P, S, p;
>   P := PerfectResiduum( G );
>   S := G;
>   for p in r do
>     S := Normaliser( S, SylowSubgroup( Intersection( S, P ), p ) );
>   od;
>   return S;
> end;;

# the hybrid group defined by G and S, with both realisations of alpha; the
# result is [ is |H| = |G|?, |U|, is the arithmetic correct? ]
gap> TestBoth := function( G, S )
>   local h;
>   h := List( [ "conj", "auts" ], real -> FromSupplement( G, S, real ) );
>   return [ ForAll( h, x -> Size( x.H ) = Size( G ) ),
>            Size( FamilyObj( One( h[1].H ) )!.U ),
>            ForAll( h, x -> CheckArithmetic( x.H, x.toG ) ) ];
> end;;
gap> TestBoth( SymmetricGroup( 5 ), Group( (4,5) ) );
[ true, 1, true ]
gap> G := MathieuGroup( 10 );;
gap> TestBoth( G, SylowSupplement( G, [ 5, 2 ] ) );
[ true, 2, true ]
gap> G := DirectProduct( MathieuGroup( 10 ), CyclicGroup( IsPermGroup, 3 ) );;
gap> TestBoth( G, SylowSupplement( G, [ 5, 2 ] ) );
[ true, 2, true ]
gap> G := Image( IsomorphismPermGroup( GL(2,9) ) );;
gap> TestBoth( G, SylowSupplement( G, [ 5, 2 ] ) );
[ true, 4, true ]
gap> G := SymmetricGroup( 12 );;
gap> TestBoth( G, SylowSupplement( G, [ 3, 2 ] ) );
[ true, 4, true ]
gap> G := WreathProduct( AlternatingGroup( 5 ), SymmetricGroup( 4 ) );;
gap> TestBoth( G, SylowSupplement( G, [ 3, 2 ] ) );
[ true, 16, true ]

# |U| is larger than the bound for the list of all images f(u)
gap> TestBoth( G, SylowSupplement( G, [ 2 ] ) );
[ true, 20736, true ]

# S = C3, where s_1 acts as an inner automorphism of order 3 and U = 1
gap> G := ClosureGroup( AlternatingGroup( 5 ), (1,2,3)(6,7,8) );;
gap> TestBoth( G, Group( (1,2,3)(6,7,8) ) );
[ true, 1, true ]

# perfect groups: S = 1, and a nontrivial S = U
gap> G := AlternatingGroup( 6 );;
gap> TestBoth( G, TrivialSubgroup( G ) );
[ true, 1, true ]
gap> TestBoth( G, SylowSubgroup( G, 2 ) );
[ true, 8, true ]

# alpha given by automorphisms: M10 with P = A6 acting on 6 points, where the
# automorphisms induced by M10 are not induced by permutations of the points
gap> G := MathieuGroup( 10 );;
gap> S := SylowSupplement( G, [ 5, 2 ] );;
gap> Q := PerfectResiduum( G );;
gap> P := AlternatingGroup( 6 );;
gap> mu := IsomorphismGroups( Q, P );;
gap> U := Intersection( S, Q );;
gap> pcgs := Concatenation( AsList( ModuloPcgs( S, U ) ), AsList( Pcgs( U ) ) );;
gap> T := PcGroupWithPcgs( PcgsByPcSequence( FamilyObj( () ), pcgs ) );;
gap> auts := List( pcgs, s -> GroupHomomorphismByImages( P, P,
>      GeneratorsOfGroup( P ), List( GeneratorsOfGroup( P ),
>        p -> Image( mu, PreImagesRepresentative( mu, p )^s ) ) ) );;
gap> H := nsgi_NewHybridGroup( P, T, 1, [ Image( mu, pcgs[2] ) ], fail, auts );;
gap> toG := x -> pcgs[1]^ExponentsOfPcElement( FamilyPcgs( T ), x![1] )[1]
>                * PreImagesRepresentative( mu, x![2] );;
gap> [ Size( H ), LargestMovedPoint( P ), CheckArithmetic( H, toG ) ];
[ 720, 6, true ]

# hybrid groups are groups
gap> h := FromSupplement( SymmetricGroup( 5 ), Group( (4,5) ), "conj" );;
gap> H := h.H;
<hybrid group of size 120 with 3 generators>
gap> [ IsGroup( H ), IsFinite( H ), IsHybridGroup( H ), One( H ) in H ];
[ true, true, true, true ]
gap> H.1;
(f1, ())
gap> One( H );
(1, ())
gap> K := Subgroup( H, [ H.1 ] );
<subgroup of a hybrid group with 1 generator>
gap> Size( K );
2
gap> K;
<subgroup of a hybrid group of size 2 with 1 generator>
gap> [ H.1 in K, H.2 in K, Random( K ) in K ];
[ true, false, true ]

#############################################################################
##
##  The constructor HybridGroup and the embeddings
##

# CheckConstructor(P, S, U, f, alpha): constructs H = HybridGroup(P,S,U,f,alpha)
# and checks on random elements that the embeddings e1: P -> H and e2: S -> H are
# injective homomorphisms with e1(f(u)) = e2(u) and e1(p)^e2(s) = e1(p^alpha(s)),
# that e2(s) lies in e1(P) if and only if s lies in U, and that |H| = |P| |S/U|;
# this determines H up to isomorphism.  The result is fail if a check fails, and
# otherwise "conj" or "auts", the realisation of alpha used in H
gap> CheckConstructor := function( P, S, U, f, alpha )
>   local H, fam, e1, e2, act, j, p, q, s, t, u;
>   H := HybridGroup( P, S, U, f, alpha );
>   fam := FamilyObj( One( H ) );
>   e1 := HybridGroupEmbedding( H, 1 );
>   e2 := HybridGroupEmbedding( H, 2 );
>   act := function( p, s )
>     if IsList( alpha ) then
>       return p^Product( [ 1 .. Length( alpha ) ], k ->
>         alpha[k]^ExponentsOfPcElement( Pcgs( S ), s )[k], () );
>     fi;
>     return Image( Image( alpha, s ), p );
>   end;
>   if Source( e1 ) <> P or Source( e2 ) <> S
>      or Size( H ) <> Size( P ) * Index( S, U ) then
>     return fail;
>   fi;
>   for j in [ 1 .. 50 ] do
>     p := Random( P );  q := Random( P );
>     s := Random( S );  t := Random( S );  u := Random( U );
>     if Image( e1, p*q ) <> Image( e1, p ) * Image( e1, q )
>        or Image( e2, s*t ) <> Image( e2, s ) * Image( e2, t )
>        or PreImagesRepresentative( e1, Image( e1, p ) ) <> p
>        or PreImagesRepresentative( e2, Image( e2, s ) ) <> s
>        or Image( e1, Image( f, u ) ) <> Image( e2, u )
>        or Image( e1, p )^Image( e2, s ) <> Image( e1, act( p, s ) )
>        or ( PreImagesRepresentative( e1, Image( e2, s ) ) <> fail ) <> ( s in U )
>        or not Image( e2, s ) * Image( e1, p ) in H then
>       return fail;
>     fi;
>   od;
>   if fam!.conj = fail then
>     return "auts";
>   fi;
>   return "conj";
> end;;

# central products of SL(2,5) with abelian groups; alpha is trivial
gap> P := Image( IsomorphismPermGroup( SL(2,5) ) );;
gap> z := First( Centre( P ), x -> Order( x ) = 2 );;
gap> S := CyclicGroup( IsPcGroup, 4 );;
gap> U := Subgroup( S, [ S.1^2 ] );;
gap> f := GroupHomomorphismByImages( U, P, [ S.1^2 ], [ z ] );;
gap> CheckConstructor( P, S, U, f, [ (), () ] );
"conj"

# the family pcgs of S does not contain a pcgs of U
gap> S := ElementaryAbelianGroup( IsPcGroup, 8 );;
gap> U := Subgroup( S, [ S.1 * S.3 ] );;
gap> f := GroupHomomorphismByImages( U, P, [ S.1 * S.3 ], [ z ] );;
gap> CheckConstructor( P, S, U, f, [ (), (), () ] );
"conj"

# the same for a nontrivial action: S = S4 x C2 acts on P = A5 via S4, and U = V4
# or U = A4, given by generators of S in an inconvenient order
gap> P := AlternatingGroup( 5 );;
gap> Q := PSL( 2, 5 );;
gap> S := DirectProduct( SymmetricGroup( IsPcGroup, 4 ), CyclicGroup( 2 ) );;
gap> perm := DirectProduct( SymmetricGroup( 4 ), Group( (1,2) ) );;
gap> iso := IsomorphismGroups( S, perm );;
gap> toS4 := s -> RestrictedPerm( Image( iso, s ), [ 1 .. 4 ] );;
gap> ForAll( [ DerivedSubgroup( S ), DerivedSubgroup( DerivedSubgroup( S ) ) ],
>      function( U )
>        local f;
>        f := GroupHomomorphismByFunction( U, P, toS4 );
>        return CheckConstructor( P, S, U, f, List( Pcgs( S ), toS4 ) ) = "conj";
>      end );
true

# S is a permutation group, and U = 1 or U = S
gap> S := Group( (1,2,3,4), (1,2) );;
gap> U := DerivedSubgroup( S );;
gap> f := GroupHomomorphismByImages( U, P, [ (1,2,3), (2,3,4) ], [ (1,2,3), (2,3,4) ] );;
gap> CheckConstructor( P, S, U, f, AsList( Pcgs( S ) ) );
"conj"
gap> U := TrivialSubgroup( S );;
gap> f := GroupHomomorphismByImages( U, P, [], [] );;
gap> CheckConstructor( P, S, U, f, AsList( Pcgs( S ) ) );
"conj"
gap> CheckConstructor( P, S, U, f, List( Pcgs( S ), s -> () ) );
"conj"
gap> S := AlternatingGroup( 4 );;
gap> f := GroupHomomorphismByImages( S, P, [ (1,2,3), (2,3,4) ], [ (1,2,3), (2,3,4) ] );;
gap> CheckConstructor( P, S, S, f, AsList( Pcgs( S ) ) );
"conj"

# S = 1
gap> S := TrivialGroup( IsPcGroup );;
gap> f := GroupHomomorphismByImages( S, P, [], [] );;
gap> CheckConstructor( P, S, S, f, [] );
"conj"

# alpha is a homomorphism into Aut(A6), where A6 acts on 6 points; S = C2 acts via
# an outer involution that is induced or not induced by a permutation
gap> P := AlternatingGroup( 6 );;
gap> A := AutomorphismGroup( P );;
gap> S := CyclicGroup( IsPcGroup, 2 );;
gap> U := TrivialSubgroup( S );;
gap> f := GroupHomomorphismByImages( U, P, [], [] );;
gap> outer := function( real )    # a random outer involution of this type
>   local a;
>   repeat
>     a := Random( A );
>   until Order( a ) = 2 and not IsInnerAutomorphism( a )
>         and ( nsgi_PermInducingAut( P, a ) = fail ) = ( real = "auts" );
>   return a;
> end;;
gap> ForAll( [ "conj", "auts" ], real -> CheckConstructor( P, S, U, f,
>      GroupHomomorphismByImages( S, A, [ S.1 ], [ outer( real ) ] ) ) = real );
true

# a non-split example: P = A6 on 6 points and S = C4 from M10
gap> G := MathieuGroup( 10 );;
gap> Q := PerfectResiduum( G );;
gap> mu := IsomorphismGroups( Q, P );;
gap> x := First( SylowSubgroup( G, 2 ), x -> not x in Q and Order( x ) = 4 );;
gap> S := CyclicGroup( IsPcGroup, 4 );;
gap> U := Subgroup( S, [ S.1^2 ] );;
gap> f := GroupHomomorphismByImages( U, P, [ S.1^2 ], [ Image( mu, x^2 ) ] );;
gap> a := GroupHomomorphismByImages( P, P, GeneratorsOfGroup( P ),
>      List( GeneratorsOfGroup( P ), p ->
>        Image( mu, PreImagesRepresentative( mu, p )^x ) ) );;
gap> CheckConstructor( P, S, U, f,
>      GroupHomomorphismByImages( S, A, [ S.1 ], [ a ] ) );
"auts"

# HybridGroupNC gives the same group as HybridGroup
gap> alpha := GroupHomomorphismByImages( S, A, [ S.1 ], [ a ] );;
gap> H := HybridGroup( P, S, U, f, alpha );
<hybrid group of size 720 with 3 generators>
gap> HybridGroupNC( P, S, U, f, alpha );
<hybrid group of size 720 with 3 generators>

# errors: wrong arguments
gap> HybridGroup( SL(2,5), S, U, f, alpha );
Error, HybridGroup: <P> must be a permutation group
gap> HybridGroup( SymmetricGroup( 6 ), S, U, f, alpha );
Error, HybridGroup: <P> must be a nontrivial perfect group
gap> HybridGroup( Group( () ), S, U, f, alpha );
Error, HybridGroup: <P> must be a nontrivial perfect group
gap> HybridGroup( P, P, U, f, alpha );
Error, HybridGroup: <S> must be a finite solvable group
gap> HybridGroup( P, SymmetricGroup( 4 ), Group( (1,2) ), f, alpha );
Error, HybridGroup: <U> must be a normal subgroup of <S>
gap> HybridGroup( P, S, S, f, alpha );
Error, HybridGroup: <f> must be a homomorphism from <U> to <P>
gap> HybridGroup( P, S, U, f, [ () ] );
Error, HybridGroup: <alpha> must contain one permutation for each element of P\
cgs(<S>)
gap> HybridGroup( P, S, U, f, IdentityMapping( S ) );
Error, HybridGroup: <alpha> must be a list, or a homomorphism from <S> to Aut(\
<P>)

# errors: the pc group S has relative orders 4 and 6
gap> lev := InfoLevel( InfoWarning );;
gap> SetInfoLevel( InfoWarning, 0 );
gap> F := FreeGroup( 2 );;
gap> C := PcGroupFpGroup( F / [ F.1^4, F.2^6, F.2^F.1 * F.2 ] );;
gap> SetInfoLevel( InfoWarning, lev );
gap> HybridGroup( P, C, C, fail, [ (), () ] );
Error, HybridGroup: Pcgs(<S>) must have prime relative orders

# errors: f and alpha do not satisfy the conditions
gap> P := AlternatingGroup( 5 );;
gap> S := DihedralGroup( IsPcGroup, 8 );;
gap> U := Centre( S );;
gap> z := U.1;;
gap> f1 := GroupHomomorphismByImages( U, P, [ z ], [ () ] );;
gap> HybridGroup( P, S, U, f1, [ (), (), () ] );
Error, HybridGroup: <f> is not injective
gap> f := GroupHomomorphismByImagesNC( U, P, [ z ], [ (1,2,3) ] );;
gap> HybridGroupNC( P, S, U, f, [ (), (), () ] );;
gap> HybridGroup( P, S, U, f, [ (), (), () ] );
Error, HybridGroup: <f> is not a homomorphism
gap> f := GroupHomomorphismByImages( U, P, [ z ], [ (1,2)(3,4) ] );;
gap> HybridGroup( P, S, U, f, [ (5,6), (), () ] );
Error, HybridGroup: <alpha> does not define automorphisms of <P>
gap> HybridGroup( P, S, U, f, [ (1,2,3), (), () ] );
Error, HybridGroup: <alpha> does not define a homomorphism from <S> to Aut(<P>\
)
gap> HybridGroup( P, S, U, f, [ (), (), () ] );
Error, HybridGroup: alpha(u) is not conjugation by f(u) for all u in <U>

# in the next example, alpha is a homomorphism and alpha(u) is conjugation by
# f(u), but f(u^s) and f(u)^alpha(s) differ by an element of Z(P)
gap> P := Image( IsomorphismPermGroup( SL(2,5) ) );;
gap> y := First( P, x -> Order( x ) = 4 );;
gap> r := First( S, x -> Order( x ) = 4 );;
gap> U := Subgroup( S, [ r ] );;
gap> f := GroupHomomorphismByImages( U, P, [ r ], [ y ] );;
gap> HybridGroup( P, S, U, f, List( Pcgs( S ), function( s )
>      if s in U then return Image( f, s ); fi; return (); end ) );
Error, HybridGroup: f(u^s) and f(u)^alpha(s) differ for some u in <U> and s in\
 <S>

# errors of HybridGroupEmbedding
gap> HybridGroupEmbedding( H, 3 );
Error, HybridGroupEmbedding: <nr> must be 1 or 2
gap> HybridGroupEmbedding( Subgroup( H, [ H.1 ] ), 1 );
Error, HybridGroupEmbedding: <H> must be a hybrid group, and not a proper subg\
roup of a hybrid group

#############################################################################
##
##  IsomorphismHybridGroup
##

# CheckIso(G, opt): constructs iso = IsomorphismHybridGroup(G, opt) and checks on
# random elements that iso is a bijective homomorphism, that it agrees with the
# embeddings of P and S, that the supplement S is as described by the manual, and
# that the permutation stored in an element (h,p) is the product of the elements
# of S that define h.  The result is fail if a check fails, and otherwise
# [ method, |G/P|, |U|, degree of P in H ]
gap> CheckIso := function( G, opt )
>   local iso, H, fam, P, e1, e2, S, U, C, info, j, g, h, p, s;
>   iso := IsomorphismHybridGroup( G, opt );
>   H := Range( iso );
>   fam := FamilyObj( One( H ) );
>   info := HybridGroupSupplementInfo( H );
>   if Size( H ) <> Size( G ) or not IsBijective( iso ) or
>      not IsIdenticalObj( Source( iso ), G ) then
>     return fail;
>   fi;
>   P := PerfectResiduum( G );
>   e1 := HybridGroupEmbedding( H, 1 );
>   e2 := HybridGroupEmbedding( H, 2 );
>   S := Source( e2 );
>   U := Intersection( S, P );
>   if Source( e1 ) <> P or not IsSubset( G, S ) or not IsSolvableGroup( S )
>      or Size( U ) <> Size( fam!.U ) then
>     return fail;
>   fi;
>   C := Centralizer( G, P );
>   if info.Method = "inP" and not ( IsSubset( S, C ) and U = Centre( P ) and
>        Index( S, C ) = Size( G ) * Size( U ) / Size( P ) / Size( C ) and
>        Index( S, C ) <= 2 ) then
>     return fail;
>   elif info.Method = "sylow" and not IsNilpotentGroup( U ) then
>     return fail;
>   fi;
>   for j in [ 1 .. 50 ] do
>     g := Random( G );  h := Random( G );  p := Random( P );  s := Random( S );
>     if Image( iso, g * h ) <> Image( iso, g ) * Image( iso, h )
>        or PreImagesRepresentative( iso, Image( iso, g ) ) <> g
>        or PreImagesRepresentative( iso, Image( iso, g ) * Image( iso, h )^-1 )
>           <> g * h^-1
>        or Image( fam!.isoperm, Image( e1, p ) * Image( e2, s ) ) <> p * s
>        or PreImagesRepresentative( fam!.isoperm, s * p )
>           <> Image( e2, s ) * Image( e1, p )
>        or not IsOne( Image( e1, p )![1] ) then
>       return fail;
>     fi;
>     if not IsBound( opt.ReduceDegree ) and Image( iso, p )![2] <> p then
>       return fail;
>     fi;
>     g := Image( iso, g )^-1 * Image( iso, h ) * Random( H );
>     if g![3] <> nsgi_HybridConjugator( fam, g![1] ) then
>       return fail;
>     fi;
>   od;
>   return [ info.Method, Size( G ) / Size( P ), Size( U ), NrMovedPoints( fam!.P ) ];
> end;;
gap> auto := rec();;  syl := rec( Method := "sylow" );;

# the groups of order 7680 with perfect residuum A5 in isom_in_P.tst
gap> grps := List( [ [0,0,1,0], [0,0,1,1], [0,0,0,1], [0,1,0,0], [0,1,1,0],
>                    [0,1,0,1], [0,1,1,1], [1,0,0,0], [1,1,0,0], [1,0,1,0],
>                    [1,1,1,0], [1,0,0,1], [1,1,0,1], [1,0,1,1], [1,1,1,1] ],
>        v -> Group( (4,5)^v[1] * (8,9,10,11), (4,5)^v[2] * (12,13,14,15),
>                    (4,5)^v[3] * (16,17,18,19), (4,5)^v[4] * (6,7),
>                    (8,10)(9,11), (12,14)(13,15), (16,18)(17,19),
>                    (1,2,3,4,5), (3,4,5) ) );;
gap> Set( grps, G -> CheckIso( G, auto ) );
[ [ "inP", 128, 1, 5 ] ]
gap> Set( grps, G -> CheckIso( G, syl ) );
[ [ "sylow", 128, 2, 5 ] ]

# further groups with the default method and the method "sylow"; the default is
# "inP" for the first four groups, where G = P C_G(P) for the first two groups,
# and [G : P C_G(P)] = 2 for the other two; the perfect residuum of the other
# groups is not in the class P, or this is not known
gap> grps := [ Image( IsomorphismPermGroup( GL(2,4) ) ),
>      Image( IsomorphismPermGroup( DirectProduct( SL(2,7), CyclicGroup( 4 ) ) ) ),
>      Image( IsomorphismPermGroup( GL(2,5) ) ), PGL(2,11),
>      Image( IsomorphismPermGroup( SmallGroup( 1440, 4591 ) ) ),
>      PGL(2,9), SymmetricGroup( 12 ), Image( IsomorphismPermGroup( GL(2,9) ) ),
>      MathieuGroup( 10 ), PGammaL(2,9),
>      WreathProduct( AlternatingGroup( 5 ), SymmetricGroup( 4 ) ) ];;
gap> for G in grps do
>      Print( CheckIso( G, auto ), " ", CheckIso( G, syl ), "\n" );
>    od;
[ "inP", 3, 1, 15 ] [ "sylow", 3, 2, 15 ]
[ "inP", 4, 2, 1344 ] [ "sylow", 4, 4, 1344 ]
[ "inP", 4, 2, 24 ] [ "sylow", 4, 4, 24 ]
[ "inP", 2, 1, 12 ] [ "sylow", 2, 2, 12 ]
[ "sylow", 2, 4, 80 ] [ "sylow", 2, 4, 80 ]
[ "sylow", 2, 2, 10 ] [ "sylow", 2, 2, 10 ]
[ "sylow", 2, 4, 12 ] [ "sylow", 2, 4, 12 ]
[ "sylow", 8, 4, 80 ] [ "sylow", 8, 4, 80 ]
[ "sylow", 2, 2, 10 ] [ "sylow", 2, 2, 10 ]
[ "sylow", 4, 2, 10 ] [ "sylow", 4, 2, 10 ]
[ "sylow", 24, 16, 20 ] [ "sylow", 24, 16, 20 ]

# perfect groups: U = S in any case
gap> CheckIso( AlternatingGroup( 6 ), auto );
[ "sylow", 1, 2, 6 ]
gap> CheckIso( AlternatingGroup( 6 ), syl );
[ "sylow", 1, 2, 6 ]
gap> CheckIso( PerfectGroup( IsPermGroup, 15360, 1 ), auto );
[ "sylow", 1, 32, 128 ]

# larger G/P
gap> D := DirectProduct( PerfectGroup( IsPermGroup, 15360, 1 ),
>           Image( IsomorphismPermGroup( SmallGroup( 512, 1000 ) ) ) );;
gap> [ CheckIso( D, auto ), CheckIso( D, syl ) ];
[ [ "sylow", 512, 32, 128 ], [ "sylow", 512, 32, 128 ] ]
gap> G := WreathProduct( SymmetricGroup( 5 ), DihedralGroup( IsPermGroup, 8 ) );;
gap> CheckIso( G, auto );
[ "sylow", 128, 16, 20 ]

# the default method is "inP" if and only if P is known to lie in the class P; this
# is decided as in the isomorphism tests for this class
gap> ForAll( Filtered( nsgi_PerfectDatabase, e -> e[1] < 8000 ), function( e )
>      local P;
>      P := Group( GeneratorsOfGroup( PerfectGroup( IsPermGroup, e[1], e[2] ) ) );
>      SetIsPerfectGroup( P, true );
>      return nsgi_IsInClassP( P ) = nsgi_IdInClassP( [ e[1], e[2] ] );
>    end );
true
gap> ForAll( Filtered( [ 5 .. 100 ], IsPrimeInt ), p -> nsgi_IsInClassP( PSL(2,p) )
>      and nsgi_IsInClassP( Image( IsomorphismPermGroup( SL(2,p) ) ) ) );
true
gap> List( [ AlternatingGroup( 6 ), AlternatingGroup( 12 ), AlternatingGroup( 24 ) ],
>          nsgi_IsInClassP );
[ false, fail, fail ]

# the permutations in the elements of H only move the points of P, also if G moves
# many more points, and if the points of P are not the first points
gap> degs := function( G, opt )
>   local H, fam;
>   H := Image( IsomorphismHybridGroup( G, opt ) );
>   fam := FamilyObj( One( H ) );
>   return [ LargestMovedPoint( G ), LargestMovedPoint( fam!.P ),
>            Maximum( List( [ 1 .. 50 ], i ->
>                LargestMovedPoint( Product( [ 1 .. 3 ], j -> Random( H ) )![3] ) ) )
>            <= LargestMovedPoint( fam!.P ) ];
> end;;
gap> G1 := DirectProduct( SymmetricGroup( 5 ), CyclicGroup( IsPermGroup, 64 ) );;
gap> G2 := DirectProduct( CyclicGroup( IsPermGroup, 64 ), SymmetricGroup( 5 ) );;
gap> [ CheckIso( G1, auto ), CheckIso( G2, auto ), CheckIso( G2, syl ) ];
[ [ "inP", 128, 1, 5 ], [ "inP", 128, 1, 5 ], [ "sylow", 128, 2, 5 ] ]
gap> [ degs( G1, auto ), degs( G2, auto ), degs( G2, rec( ReduceDegree := true ) ) ];
[ [ 69, 5, true ], [ 69, 69, true ], [ 69, 5, true ] ]

# a given sequence of primes, which is completed by the other prime divisors
gap> G := Image( IsomorphismPermGroup( SmallGroup( 1440, 4591 ) ) );;
gap> List( [ [ 5 ], [ 2 ], [ 3, 5 ] ], r -> CheckIso( G, rec( Primes := r ) ) );
[ [ "sylow", 2, 4, 80 ], [ "sylow", 2, 16, 80 ], [ "sylow", 2, 8, 80 ] ]
gap> HybridGroupSupplementInfo( Image(
>      IsomorphismHybridGroup( G, rec( Primes := [ 3 ] ) ) ) );
rec( Method := "sylow", Primes := [ 3, 2, 5 ] )

# a given supplement
gap> G := SymmetricGroup( 5 );;
gap> CheckIso( G, rec( Supplement := Group( (4,5) ) ) );
[ "supplement", 2, 1, 5 ]
gap> CheckIso( G, rec( Supplement := Group( (1,2,3,4), (1,2) ) ) );
[ "supplement", 2, 12, 5 ]
gap> iso := IsomorphismHybridGroup( G, rec( Supplement := Group( (1,2) ) ) );;
gap> Source( HybridGroupEmbedding( Image( iso ), 2 ) );
Group([ (1,2) ])
gap> M := Image( IsomorphismPermGroup( GL(2,5) ) );;
gap> CheckIso( M, rec( Supplement := Normalizer( M, SylowSubgroup( M, 5 ) ) ) );
[ "supplement", 4, 20, 24 ]

# the attribute HybridGroupSupplementInfo can be used as optional argument
gap> G := PGL(2,9);;
gap> H := Image( IsomorphismHybridGroup( G, rec( Supplement :=
>           Normalizer( G, SylowSubgroup( G, 3 ) ) ) ) );;
gap> CheckIso( G, HybridGroupSupplementInfo( H ) );
[ "supplement", 2, 36, 10 ]

# the option ReduceDegree: several orbits, a regular action (blocks), no reduction
gap> reduce := function( G, method )
>   return CheckIso( G, rec( Method := method, ReduceDegree := true ) );
> end;;
gap> S5 := SymmetricGroup( 5 );;
gap> hom := ActionHomomorphism( S5, Concatenation( Combinations( [ 1 .. 5 ], 2 ),
>             Arrangements( [ 1 .. 5 ], 3 ), Arrangements( [ 1 .. 5 ], 1 ) ),
>             function( x, g )
>               if Length( x ) = 2 then return OnSets( x, g ); fi;
>               return OnTuples( x, g );
>             end );;
gap> G := Image( hom );;
gap> [ NrMovedPoints( G ), CheckIso( G, auto ), reduce( G, "inP" ) ];
[ 75, [ "inP", 2, 1, 75 ], [ "inP", 2, 1, 5 ] ]
gap> G := Image( RegularActionHomomorphism( SmallGroup( 240, 90 ) ) );;
gap> [ CheckIso( G, auto ), reduce( G, "inP" ), reduce( G, "sylow" ) ];
[ [ "inP", 2, 2, 240 ], [ "inP", 2, 2, 40 ], [ "sylow", 2, 4, 40 ] ]
gap> reduce( SymmetricGroup( 12 ), "sylow" );
[ "sylow", 2, 4, 12 ]

# two orbits are required for a faithful action of P = A5 x A5
gap> G := DirectProduct( AlternatingGroup( 5 ), SymmetricGroup( 5 ) );;
gap> G := Action( G, Concatenation( [ 1 .. 10 ],
>           Combinations( [ 1 .. 5 ], 2 ) ), function( x, g )
>      if IsInt( x ) then return x^g; fi; return OnSets( x, g ); end );;
gap> [ CheckIso( G, auto ), reduce( G, "sylow" ) ];
[ [ "sylow", 2, 4, 20 ], [ "sylow", 2, 4, 10 ] ]

# errors
gap> G := MathieuGroup( 10 );;
gap> IsomorphismHybridGroup( SymmetricGroup( 4 ) );
Error, IsomorphismHybridGroup: <G> must be a non-solvable permutation group
gap> IsomorphismHybridGroup( GL(2,5) );
Error, IsomorphismHybridGroup: <G> must be a non-solvable permutation group
gap> IsomorphismHybridGroup( G, rec( Method := "inP" ) );
Error, IsomorphismHybridGroup: the perfect residuum of <G> does not lie in the\
 class P
gap> IsomorphismHybridGroup( SymmetricGroup( 12 ), rec( Method := "inP" ) );
Error, IsomorphismHybridGroup: it is not known whether the perfect residuum of\
 <G> lies in the class P
gap> IsomorphismHybridGroup( G, rec( Method := "complement" ) );
Error, IsomorphismHybridGroup: unknown method in <opt>
gap> IsomorphismHybridGroup( G, rec( Methods := "sylow" ) );
Error, IsomorphismHybridGroup: unknown component Methods in <opt>
gap> IsomorphismHybridGroup( G, rec( Method := "supplement" ) );
Error, IsomorphismHybridGroup: the method "supplement" requires the component \
Supplement
gap> IsomorphismHybridGroup( G, rec( Automorphisms := [] ) );
Error, IsomorphismHybridGroup: unknown component Automorphisms in <opt>
gap> IsomorphismHybridGroup( G, rec( Method := "sylow", Supplement := G ) );
Error, IsomorphismHybridGroup: the component Supplement requires the method "s\
upplement"
gap> IsomorphismHybridGroup( G, rec( Primes := [ 2, 4 ] ) );
Error, IsomorphismHybridGroup: <opt>.Primes must be a list of distinct primes
gap> IsomorphismHybridGroup( G, rec( ReduceDegree := 5 ) );
Error, IsomorphismHybridGroup: <opt>.ReduceDegree must be true or false
gap> IsomorphismHybridGroup( G, rec( Supplement := SymmetricGroup( 3 ) ) );
Error, IsomorphismHybridGroup: the given supplement must be a subgroup of <G>
gap> IsomorphismHybridGroup( G, rec( Supplement := SylowSubgroup( G, 3 ) ) );
Error, IsomorphismHybridGroup: the given subgroup is not a supplement to the p\
erfect residuum of <G>
gap> IsomorphismHybridGroup( G, rec( Supplement := G ) );
Error, IsomorphismHybridGroup: the given supplement must be solvable
gap> IsomorphismHybridGroup( G, "sylow" );
Error, IsomorphismHybridGroup: <opt> must be a record

#
gap> STOP_TEST("hybrid.tst");
