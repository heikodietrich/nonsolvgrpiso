#############################################################################
##
##  isom_in_P.tst                                      nonsolvgrpiso package
##
##  Tests of IsIsomorphicNonsolvableGroups_inP (non-constructive) and
##  IsomorphismNonsolvableGroups_inP (constructive).  Every map returned by
##  the constructive test is checked to be an isomorphism.
##
gap> START_TEST("isom_in_P.tst");

# IsIso(G, H, iso): is the map iso: G -> H an isomorphism?  The images of the
# generators define a homomorphism if and only if GroupHomomorphismByImages
# does not return fail.
gap> IsIso := function( G, H, iso )
>   local gens, hom;
>   gens := GeneratorsOfGroup( G );
>   hom := GroupHomomorphismByImages( G, H, gens,
>                                     List( gens, g -> Image( iso, g ) ) );
>   return hom <> fail and IsBijective( hom );
> end;;

# Check(G, H): the results [nc, c] of the non-constructive test and of the
# constructive test, where c is true if the constructive test returns an
# isomorphism (verified with IsIso), and false or fail otherwise
gap> Check := function( G, H )
>   local nc, c;
>   nc := IsIsomorphicNonsolvableGroups_inP( G, H );
>   c := IsomorphismNonsolvableGroups_inP( G, H );
>   if c = false or c = fail then
>     return [ nc, c ];
>   fi;
>   return [ nc, IsIso( G, H, c ) ];
> end;;

# Relabel(G): an isomorphic copy of G, as a permutation group on other points
gap> Relabel := function( G )
>   local H;
>   H := Image( IsomorphismPermGroup( G ) );
>   H := H^Random( SymmetricGroup( Maximum( 2, LargestMovedPoint( H ) ) ) );
>   return Group( GeneratorsOfGroup( H ) );
> end;;

# 15 groups of order 7680 with perfect residuum A5 and [G : PC] = 2;
# grps[1] is isomorphic to grps[i] if and only if i in [4,5,8,9,10,11]
gap> grps := List( [ [0,0,1,0], [0,0,1,1], [0,0,0,1], [0,1,0,0], [0,1,1,0],
>                    [0,1,0,1], [0,1,1,1], [1,0,0,0], [1,1,0,0], [1,0,1,0],
>                    [1,1,1,0], [1,0,0,1], [1,1,0,1], [1,0,1,1], [1,1,1,1] ],
>        v -> Group( (4,5)^v[1] * (8,9,10,11), (4,5)^v[2] * (12,13,14,15),
>                    (4,5)^v[3] * (16,17,18,19), (4,5)^v[4] * (6,7),
>                    (8,10)(9,11), (12,14)(13,15), (16,18)(17,19),
>                    (1,2,3,4,5), (3,4,5) ) );;
gap> res := List( [ 2 .. 15 ], i -> Check( grps[1], grps[i] ) );;
gap> ForAll( res, r -> r[1] = r[2] );
true
gap> Filtered( [ 2 .. 15 ], i -> res[i-1][1] = true );
[ 4, 5, 8, 9, 10, 11 ]
gap> Check( grps[1], Relabel( grps[5] ) );
[ true, true ]

# G = P C_G(P) with P = SL(2,5), so |Z(P)| = 2 and S = C
gap> G := DirectProduct( SL(2,5), CyclicGroup( IsPermGroup, 4 ) );;
gap> Check( G, Relabel( G ) );
[ true, true ]

# P = SL(2,5) with [G : PC] = 2, and two non-isomorphic such groups
gap> Check( SmallGroup( 240, 89 ), Relabel( SmallGroup( 240, 89 ) ) );
[ true, true ]
gap> Check( SmallGroup( 240, 90 ), Relabel( SmallGroup( 240, 90 ) ) );
[ true, true ]
gap> Check( SmallGroup( 240, 89 ), SmallGroup( 240, 90 ) );
[ false, false ]

# P = PSL(2,7), and groups of the same order with different [G : PC]
gap> G := DirectProduct( PGL(2,7), CyclicGroup( IsPermGroup, 2 ) );;
gap> Check( G, Relabel( G ) );
[ true, true ]
gap> H := DirectProduct( PSL(2,7), CyclicGroup( IsPermGroup, 2 ),
>                        CyclicGroup( IsPermGroup, 2 ) );;
gap> Check( G, H );
[ false, false ]

# matrix groups: SL(2,13).2 in GL(2,13), and PGL(2,31)
gap> G := Group( Concatenation( GeneratorsOfGroup( SL(2,13) ),
>                               [ DiagonalMat( [ Z(13), Z(13)^0 ] ) ] ) );;
gap> Check( G, Relabel( G ) );
[ true, true ]
gap> Check( PGL(2,31), Relabel( PGL(2,31) ) );
[ true, true ]

# groups of different orders
gap> Check( PGL(2,7), PGL(2,11) );
[ false, false ]

# groups of the same order whose perfect residua have different orders,
# and non-isomorphic residua outside \mathcal{P}
gap> Check( DirectProduct( PSL(2,7), CyclicGroup( IsPermGroup, 5 ) ),
>           DirectProduct( AlternatingGroup(5), CyclicGroup( IsPermGroup, 14 ) ) );
[ false, false ]
gap> M := DirectProduct( MathieuGroup( 23 ), CyclicGroup( IsPermGroup, 2 ) );;
gap> Check( M, DirectProduct( AlternatingGroup( 5 ),
>                             CyclicGroup( IsPermGroup, Size( M ) / 60 ) ) );
[ false, false ]
gap> Check( DirectProduct( SymmetricGroup( 6 ), CyclicGroup( IsPermGroup, 2 ) ),
>           DirectProduct( SL(2,9), CyclicGroup( IsPermGroup, 2 ) ) );
[ false, false ]

# the returned isomorphism is known to be bijective, also for matrix groups
gap> G := DirectProduct( PGL(2,7), CyclicGroup( IsPermGroup, 4 ) );;
gap> HasIsBijective( IsomorphismNonsolvableGroups_inP( G, Relabel( G ) ) );
true
gap> HasIsBijective( IsomorphismNonsolvableGroups_inP( SL(2,5), Relabel( SL(2,5) ) ) );
true

# P = A6 does not lie in \mathcal{P}, since |Out(A6)| = 4
gap> Check( SymmetricGroup( 6 ), Relabel( SymmetricGroup( 6 ) ) );
[ fail, fail ]

# perfect residua that cannot be identified: the non-constructive test
# returns fail, the constructive test uses the fallback branch
gap> M := DirectProduct( MathieuGroup( 23 ), CyclicGroup( IsPermGroup, 2 ) );;
gap> Check( M, Relabel( M ) );
warning: fallback branch, likely to be slow
[ fail, true ]

# P = A10 (order 1814400) is identified and, by the database, does not lie
# in \mathcal{P}; no fallback branch is needed
gap> Check( SymmetricGroup( 10 ), Relabel( SymmetricGroup( 10 ) ) );
[ fail, fail ]
gap> A := DirectProduct( PSp(6,3), CyclicGroup( IsPermGroup, 2 ) );;
gap> B := Image( IsomorphismPermGroup( Omega(7,3) ) );;
gap> B := Image( SmallerDegreePermutationRepresentation( B ) );;
gap> B := DirectProduct( B, CyclicGroup( IsPermGroup, 2 ) );;
gap> Size( A ) = Size( B );
true
gap> Check( A, B );
warning: fallback branch, likely to be slow
[ fail, false ]

# the groups must be non-solvable
gap> IsIsomorphicNonsolvableGroups_inP( SymmetricGroup( 4 ), SymmetricGroup( 4 ) );
Error, IsIsomorphicNonsolvableGroups_inP: the groups must be non-solvable
gap> IsomorphismNonsolvableGroups_inP( SymmetricGroup( 4 ), SymmetricGroup( 4 ) );
Error, IsomorphismNonsolvableGroups_inP: the groups must be non-solvable

# the database has exactly one entry for every group in PerfectIdRange(),
# except for the orders 245760, 344064, 491520, 688128, 983040, 1376256 and 1966080
gap> List( nsgi_PerfectDatabase, e -> e{ [ 1, 2 ] } ) =
>    Concatenation( List( Filtered( PerfectIdRange(), n -> n > 1 and
>                         not n in [ 245760, 344064, 491520, 688128,
>                                   983040, 1376256, 1966080 ] ),
>                         n -> List( [ 1 .. NrPerfectGroups( n ) ], k -> [ n, k ] ) ) );
true
gap> IsSSortedList( nsgi_PerfectDatabase );
true

# residua of order at least 245760 are supported via the database
gap> P := Group( GeneratorsOfGroup( PerfectGroup( 322560, 4 ) ) );;
gap> nsgi_IdInClassP( [ 322560, 4 ] );
true
gap> G1 := DirectProduct( P, CyclicGroup( IsPermGroup, 2 ) );;
gap> G2 := G1^Random( SymmetricGroup( LargestMovedPoint( G1 ) ) );;
gap> IsIsomorphicNonsolvableGroups_inP( G1, G2 );
true
gap> IsIso( G1, G2, IsomorphismNonsolvableGroups_inP( G1, G2 ) );
true
gap> nsgi_IdInClassP( [ 1290240, 33 ] );
false
gap> STOP_TEST("isom_in_P.tst");
