#############################################################################
##
##  hybrid.gd                                          nonsolvgrpiso package
##
##  Declarations for hybrid groups.
##
##  A hybrid group Hyb(P,S,U,f,alpha) describes a non-solvable group G with
##  perfect residuum P and a solvable supplement S, so G = PS, where
##  U = S meet P; here P is a permutation group and S is a pc group.  The
##  definition is given in hybrid.gi.  A hybrid group is a GAP group.
##
##  Developed with the assistance of Claude (Claude Code)
##
#############################################################################


#############################################################################
##
##  IsHybridGroupElement: the elements (h,p) of hybrid groups.  All elements
##  of a hybrid group lie in one family, which stores the data defining the
##  group (see hybrid.gi), and each hybrid group has its own family.
##
DeclareCategory( "IsHybridGroupElement",
    IsMultiplicativeElementWithInverse and IsAssociativeElement and
    IsFiniteOrderElement and CanEasilySortElements );

DeclareCategoryCollections( "IsHybridGroupElement" );

InstallTrueMethod( IsGeneratorsOfMagmaWithInverses,
    IsHybridGroupElementCollection );

InstallTrueMethod( IsSubsetLocallyFiniteGroup,
    IsHybridGroupElementCollection );


#############################################################################
##
##  IsHybridGroup: groups of hybrid group elements, that is, hybrid groups
##  and their subgroups
##
DeclareSynonym( "IsHybridGroup", IsGroup and IsHybridGroupElementCollection );


#############################################################################
##
##  The representation of the elements as positional objects [ h, p, c ] or
##  [ h, p ], see hybrid.gi
##
DeclareRepresentation( "IsHybridGroupElementRep",
    IsPositionalObjectRep and IsHybridGroupElement );


#############################################################################
##
##  The constructor of hybrid groups from abstract data, see hybrid.gi
##
#! @Chapter Introduction
#! @Section Overview
#!   <P/>
#!   The package also provides <E>hybrid groups</E>
#!   (Chapter <Ref Chap="Chapter_hybrid"/>): this is a representation of finite
#!   non-solvable groups by a perfect permutation group and a solvable pc group.
#!   There is no restriction on the perfect residuum.

#! @Chapter Hybrid groups
#! @ChapterLabel hybrid

#!   This chapter describes hybrid groups, which represent a finite
#!   non-solvable group by a perfect permutation group, a solvable pc group, and
#!   the data that connects them.  Hybrid groups can be constructed from
#!   abstract data, with <Ref Func="HybridGroup"/>, and from a permutation
#!   group, with <Ref Func="IsomorphismHybridGroup"/>.  They are useful for
#!   groups that have no faithful permutation representation of small degree,
#!   see Section <Ref Sect="Section_hybridbenefits"/>.  Tests of all functions
#!   in this chapter are in the file <F>tst/hybrid.tst</F>.

#! @Section Definition of hybrid groups
#! @SectionLabel hybriddef
#!   Let <M>G</M> be a non-solvable group with perfect residuum <M>P</M>, let
#!   <M>S</M> be a solvable supplement to <M>P</M> in <M>G</M>, that is,
#!   <M>G=PS</M>, and let <M>U=S\cap P</M>.  A <E>hybrid group</E> describes
#!   <M>G</M> by a permutation group isomorphic to <M>P</M>, a pc group
#!   isomorphic to <M>S</M>, and the data that connects these two groups.
#!   It is defined by a tuple <M>(P,S,U,f,\alpha)</M>, where
#!   <List>
#!   <Item>
#!     <M>P</M> is a nontrivial perfect permutation group, <M>S</M> is a
#!     solvable group, and <M>U</M> is a normal subgroup of <M>S</M>;
#!   </Item>
#!   <Item>
#!     <M>f\colon U\to P</M> is an injective homomorphism and
#!     <M>\alpha\colon S\to Aut(P)</M> is a homomorphism, such that
#!     <M>\alpha(u)</M> is conjugation by <M>f(u)</M> for all
#!     <M>u\in U</M>, and <M>f(u^s)=f(u)^{{\alpha(s)}}</M> for all
#!     <M>u\in U</M> and <M>s\in S</M>.
#!   </Item>
#!   </List>
#!   Let <M>T</M> be a transversal of <M>U</M> in <M>S</M>; every
#!   <M>s\in S</M> can uniquely be written as
#!   <M>s=\textrm{head}(s) \textrm{tail}(s)</M> with
#!   <M>\textrm{head}(s)\in T</M> and <M>\textrm{tail}(s)\in U</M>.  The hybrid
#!   group consists
#!   of all pairs <M>(h,p)</M> with <M>h\in T</M> and <M>p\in P</M>, and the
#!   multiplication is
#!   <Display Mode="M">(h,p)(k,q) = (\textrm{head}(hk), f(\textrm{tail}(hk)) p^{{\alpha(k)}} q).</Display>
#!   The perfect residuum of this group is <M>\{(1,p) : p\in P\}</M>, which
#!   is isomorphic to <M>P</M>, and the elements
#!   <M>(\textrm{head}(s),f(\textrm{tail}(s)))</M>
#!   with <M>s\in S</M> form a supplement isomorphic to <M>S</M>.  The
#!   elements of a hybrid group are displayed as pairs <C>(h, p)</C>, where a
#!   trivial <M>h</M> is displayed as <C>1</C>.

#! @Section Hybrid groups from abstract data
#! @SectionLabel hybridabstract

#! @BeginGroup HybridGroupConstructors
#! @Arguments P, S, U, f, alpha
#! @Returns a hybrid group
#! @Description
#!   This function returns the hybrid group defined by the tuple
#!   <M>(P,S,U,f,\alpha)</M>, see Section <Ref Sect="Section_hybriddef"/>.
#!   Here <A>P</A> is a nontrivial perfect permutation group, <A>S</A> is a
#!   finite solvable group, <A>U</A> is a normal subgroup of <A>S</A>, and
#!   <A>f</A> is an injective homomorphism from <A>U</A> to <A>P</A>.  The
#!   homomorphism <M>\alpha</M> is given by <A>alpha</A> in one of two ways:
#!   <List>
#!   <Item>
#!     a homomorphism from <A>S</A> to the automorphism group of <A>P</A>, or
#!   </Item>
#!   <Item>
#!     a list of permutations, with one entry for each element of
#!     <C>Pcgs( <A>S</A> )</C>: the <M>k</M>-th element of
#!     <C>Pcgs( <A>S</A> )</C> acts on <A>P</A> as conjugation by the
#!     <M>k</M>-th entry.  Only the action on <A>P</A> matters, so the
#!     permutations do not have to satisfy the relations of <A>S</A>.
#!   </Item>
#!   </List>
#!   An error is raised if the input does not define a hybrid group; the
#!   function <C>HybridGroupNC</C> does not check this.  The relative orders of
#!   <C>Pcgs( <A>S</A> )</C> must be primes; a pc group without this property
#!   can be replaced by an isomorphic one with <C>IsomorphismRefinedPcGroup</C>.
#!   The group <A>S</A> is stored as a pc group whose pcgs contains a pcgs of
#!   <A>U</A>; if <A>S</A> is not of this form, then it is replaced by an
#!   isomorphic pc group, see <Ref Func="HybridGroupEmbedding"/>.
DeclareGlobalFunction( "HybridGroup" );
#! @Arguments P, S, U, f, alpha
DeclareGlobalFunction( "HybridGroupNC" );
#! @EndGroup

#!   If <M>U=1</M>, then the hybrid group is the semidirect product of <M>S</M>
#!   and <M>P</M> defined by <M>\alpha</M>.  We take <M>P=A_5</M> and let the
#!   generator of the cyclic group <M>S</M> of order 2 act on <M>P</M> as
#!   conjugation by <M>(4,5)</M>, so the hybrid group is isomorphic to
#!   <M>S_5</M>.  Its elements are pairs <C>(h, p)</C>, where <C>h</C> is an
#!   element of the pc group <M>S</M> and <C>p</C> is a permutation in
#!   <M>P</M>.
#! @BeginExampleSession
#! gap> P := AlternatingGroup( 5 );;
#! gap> S := CyclicGroup( IsPcGroup, 2 );;
#! gap> U := TrivialSubgroup( S );;
#! gap> f := GroupHomomorphismByImages( U, P, [], [] );;
#! gap> H := HybridGroup( P, S, U, f, [ (4,5) ] );
#! <hybrid group of size 120 with 3 generators>
#! gap> GeneratorsOfGroup( H );
#! [ (f1, ()), (1, (1,2,3,4,5)), (1, (3,4,5)) ]
#! gap> x := H.1 * H.2;
#! (f1, (1,2,3,4,5))
#! gap> [ x^2, x^-1, Order( x ) ];
#! [ (1, (1,3)(2,4)), (f1, (1,4,5,3,2)), 4 ]
#! @EndExampleSession
#!   The automorphisms <M>\alpha(s)</M> do not have to be induced by
#!   permutations of the points of <M>P</M>.  The Mathieu group <M>M_{10}</M>
#!   contains <M>P=A_6</M> as a subgroup of index 2, and it is a non-split
#!   extension of <M>P</M>, so here <M>U\neq 1</M>.  We use an automorphism
#!   <M>b</M> of order 4 of <M>P</M> that maps <M>(1,2,3)</M> to a product of
#!   two 3-cycles; then <M>b^2</M> is conjugation by an involution
#!   <M>u\in P</M>.  We take the cyclic group <M>S</M> of order 4, where the
#!   generator acts as <M>b</M>, and <M>f</M> maps the square of the generator
#!   to <M>u</M>.
#! @BeginExampleSession
#! gap> P := AlternatingGroup( 6 );;
#! gap> A := AutomorphismGroup( P );;
#! gap> b := First( A, a -> Order( a ) = 4 and NrMovedPoints( (1,2,3)^a ) = 6 );;
#! gap> u := First( P, u -> Order( u ) = 2 and
#! >                    ForAll( GeneratorsOfGroup( P ), p -> p^u = (p^b)^b ) );;
#! gap> S := CyclicGroup( IsPcGroup, 4 );;
#! gap> U := Subgroup( S, [ S.1^2 ] );;
#! gap> f := GroupHomomorphismByImages( U, P, [ S.1^2 ], [ u ] );;
#! gap> alpha := GroupHomomorphismByImages( S, A, [ S.1 ], [ b ] );;
#! gap> H := HybridGroup( P, S, U, f, alpha );
#! <hybrid group of size 720 with 3 generators>
#! @EndExampleSession
#!   To construct an isomorphism from <M>H</M> to <M>M_{10}</M>, we let
#!   <M>H</M> act by conjugation on the 10 Sylow 3-subgroups of its perfect
#!   residuum, using the embedding of <M>P</M> into <M>H</M> (see
#!   <Ref Func="HybridGroupEmbedding"/>).  This action is faithful, and its
#!   image is isomorphic to <C>MathieuGroup( 10 )</C>.
#! @BeginExampleSession
#! gap> e1 := HybridGroupEmbedding( H, 1 );;
#! gap> Q := Set( SylowSubgroup( P, 3 ), q -> Image( e1, q ) );;
#! gap> hom := ActionHomomorphism( H, Orbit( H, Q, OnSets ), OnSets );;
#! gap> [ NrMovedPoints( Image( hom ) ), Size( Image( hom ) ) ];
#! [ 10, 720 ]
#! gap> iso := hom * IsomorphismGroups( Image( hom ), MathieuGroup( 10 ) );;
#! gap> IsBijective( iso );
#! true
#! @EndExampleSession

#! @Arguments H, nr
#! @Returns an injective homomorphism
#! @Description
#!   Let <A>H</A> be the hybrid group defined by the tuple
#!   <M>(P,S,U,f,\alpha)</M>.  This function returns the embedding
#!   <M>P\to H</M>, <M>p\mapsto (1,p)</M>, if <A>nr</A> is 1, and the
#!   embedding <M>S\to H</M>,
#!   <M>s\mapsto (\textrm{head}(s),f(\textrm{tail}(s)))</M>, if
#!   <A>nr</A> is 2.  The sources of these embeddings are the groups
#!   <M>P</M> and <M>S</M> that were used to construct <A>H</A>.
DeclareGlobalFunction( "HybridGroupEmbedding" );

#!   If <M>U\neq 1</M>, then <M>U</M> is identified with its image under
#!   <M>f</M> in <M>P</M>.  The following hybrid group is the central product
#!   of <M>SL(2,5)</M> and the cyclic group <M>S</M> of order 4: here <M>U</M>
#!   has order 2, <M>f</M> maps <M>U</M> to the centre of <M>P</M>, and
#!   <M>\alpha</M> is trivial.
#! @BeginExampleSession
#! gap> P := Image( IsomorphismPermGroup( SL(2,5) ) );;
#! gap> z := First( Centre( P ), x -> Order( x ) = 2 );;
#! gap> S := CyclicGroup( IsPcGroup, 4 );;
#! gap> U := Subgroup( S, [ S.1^2 ] );;
#! gap> f := GroupHomomorphismByImages( U, P, [ S.1^2 ], [ z ] );;
#! gap> H := HybridGroup( P, S, U, f, [ (), () ] );
#! <hybrid group of size 240 with 3 generators>
#! gap> e1 := HybridGroupEmbedding( H, 1 );;
#! gap> e2 := HybridGroupEmbedding( H, 2 );;
#! gap> s := Image( e2, S.1 );
#! (f1, ())
#! gap> s^2 = Image( e1, z );
#! true
#! gap> ForAll( GeneratorsOfGroup( P ),
#! >            p -> s * Image( e1, p ) = Image( e1, p ) * s );
#! true
#! @EndExampleSession


#############################################################################
##
##  Hybrid groups defined by permutation groups, see supplement.gi
##
#! @Section Hybrid groups from permutation groups
#! @SectionLabel hybridfrom

#! @Arguments G[, opt]
#! @Returns an isomorphism from <A>G</A> to a hybrid group
#! @Description
#!   For a non-solvable permutation group <A>G</A>, this function returns an
#!   isomorphism from <A>G</A> to a hybrid group <M>H</M> defined by the perfect
#!   residuum <M>P</M> of <A>G</A> and a solvable supplement <M>S</M> to
#!   <M>P</M> in <A>G</A>.  The isomorphism maps <M>p\in P</M> to
#!   <M>(1,p)</M>, unless the option <C>ReduceDegree</C> is used.  Other
#!   finite groups first have to be converted to permutation groups, for
#!   example, with <C>IsomorphismPermGroup</C>.
#!   <P/>
#!   The supplement <M>S</M> is determined with one of the following methods.
#!   By default, the method <C>"inP"</C> is used if <M>P</M> is known to lie in
#!   the class &calP; (see Section <Ref Sect="Section_classP"/>), and the
#!   method <C>"sylow"</C> otherwise.  A method can be chosen with the optional
#!   record <A>opt</A>; then an error is raised if it cannot be applied.
#!   <List>
#!   <Mark><C>rec( Method := "inP" )</C></Mark>
#!   <Item>
#!     <M>P</M> must be known to lie in &calP;.  Then <M>S</M> is the supplement
#!     of the supplement flag of <A>G</A> <Cite Key="AD"/>: if <M>C=C_G(P)</M>,
#!     then <M>S=C</M> if <M>G=PC</M>, and <M>S=\langle C,x\rangle</M> for some
#!     <M>x\in G\setminus PC</M> with <M>x^2\in C</M> otherwise.  Here
#!     <M>S\cap P=Z(P)</M>.
#!   </Item>
#!   <Mark><C>rec( Method := "sylow", Primes := r )</C></Mark>
#!   <Item>
#!     Starting with <M>S=G</M>, the group <M>S</M> is replaced by the
#!     normaliser in <M>S</M> of a Sylow <M>q</M>-subgroup of <M>S\cap P</M>,
#!     where <M>q</M> runs through the list <C>r</C> of primes, followed by
#!     the other prime divisors of <M>|P|</M>.  Then <M>S\cap P</M> is
#!     nilpotent.  If <C>Primes</C> is not given, then an ordering of the prime
#!     divisors of <M>|P|</M> is used for which <M>|S\cap P|</M> is as small as
#!     possible.
#!   </Item>
#!   <Mark><C>rec( Supplement := S )</C></Mark>
#!   <Item>
#!     The given solvable supplement <C>S</C> to <M>P</M> in <A>G</A> is used.
#!   </Item>
#!   </List>
#!   For the first two methods, <M>S</M> is unique up to conjugation in
#!   <A>G</A>.  If <A>opt</A> has the component <C>ReduceDegree := true</C>, then
#!   <M>P</M> is replaced by an isomorphic permutation group of smaller degree,
#!   if one can be found easily.
DeclareGlobalFunction( "IsomorphismHybridGroup" );

#!   In the following examples, <C>supp</C> describes the structure of the
#!   supplement <M>S</M> used by an isomorphism.  For <M>G=PGL(2,11)</M>, the
#!   perfect residuum <M>P=PSL(2,11)</M> lies in &calP; and <M>C_G(P)=1</M>, so
#!   the default method <C>"inP"</C> yields a supplement of order 2.
#! @BeginExampleSession
#! gap> supp := iso -> StructureDescription(
#! >                      Source( HybridGroupEmbedding( Image( iso ), 2 ) ) );;
#! gap> G := PGL(2,11);;
#! gap> iso := IsomorphismHybridGroup( G );;
#! gap> Image( iso );
#! <hybrid group of size 1320 with 4 generators>
#! gap> g := G.1 * G.2;;
#! gap> PreImagesRepresentative( iso, Image( iso, g ) ) = g;
#! true
#! gap> supp( iso );
#! "C2"
#! gap> supp( IsomorphismHybridGroup( G, rec( Method := "sylow" ) ) );
#! "C2 x C2"
#! @EndExampleSession
#!   The perfect residuum <M>A_6</M> of <M>M_{10}</M> does not lie in &calP;,
#!   so the default is the method <C>"sylow"</C>; the supplement depends on the
#!   ordering of the primes.
#! @BeginExampleSession
#! gap> M := MathieuGroup( 10 );;
#! gap> supp( IsomorphismHybridGroup( M ) );
#! "C4"
#! gap> supp( IsomorphismHybridGroup( M, rec( Primes := [ 2 ] ) ) );
#! "QD16"
#! gap> IsomorphismHybridGroup( M, rec( Method := "inP" ) );
#! Error, IsomorphismHybridGroup: the perfect residuum of <G> does not lie in the\
#!  class P
#! @EndExampleSession
#!   Every solvable supplement can be given.  The following two complements to
#!   <M>A_6</M> in <M>S_6</M> are not conjugate in <M>S_6</M>, and the same
#!   permutation is represented by different elements of the two hybrid groups.
#! @BeginExampleSession
#! gap> G := SymmetricGroup( 6 );;
#! gap> iso1 := IsomorphismHybridGroup( G, rec( Supplement := Group( (1,2) ) ) );;
#! gap> iso2 := IsomorphismHybridGroup( G,
#! >                rec( Supplement := Group( (1,2)(3,4)(5,6) ) ) );;
#! gap> [ Image( iso1, (1,2,3,4,5,6) ), Image( iso2, (1,2,3,4,5,6) ) ];
#! [ (f1, (1,3,4,5,6)), (f1, (1,3,5)) ]
#! @EndExampleSession
#!   With <C>ReduceDegree := true</C>, the permutations in the hybrid group lie
#!   in a group of smaller degree.  Here <A>G</A> is the regular permutation
#!   representation of <M>S_5</M>, of degree 120, and <M>P=A_5</M> acts on 6
#!   points in the hybrid group.
#! @BeginExampleSession
#! gap> reg := RegularActionHomomorphism( SymmetricGroup( 5 ) );;
#! gap> G := Image( reg );;
#! gap> g := Image( reg, (1,2,3,4,5) );;
#! gap> iso := IsomorphismHybridGroup( G, rec( ReduceDegree := true ) );;
#! gap> Image( iso, g );
#! (1, (2,3,4,5,6))
#! gap> PreImagesRepresentative( iso, Image( iso, g ) ) = g;
#! true
#! @EndExampleSession

#! @Arguments H
#! @Returns a record
#! @Description
#!   For a hybrid group <A>H</A> constructed by
#!   <Ref Func="IsomorphismHybridGroup"/>, this attribute is a record that
#!   describes how the supplement <M>S</M> was determined.  Its component
#!   <C>Method</C> is <C>"inP"</C>, <C>"sylow"</C>, or <C>"supplement"</C>;
#!   for the last two methods, it also has the component <C>Primes</C> or
#!   <C>Supplement</C>, respectively.  The record can be used as optional
#!   argument of <Ref Func="IsomorphismHybridGroup"/>.
DeclareAttribute( "HybridGroupSupplementInfo", IsHybridGroup );

#!   For <M>G=S_7</M>, the default is the method <C>"sylow"</C>, and the
#!   ordering of the primes is stored; we use it for a conjugate of <M>G</M>.
#! @BeginExampleSession
#! gap> G := SymmetricGroup( 7 );;
#! gap> opt := HybridGroupSupplementInfo( Image( IsomorphismHybridGroup( G ) ) );
#! rec( Method := "sylow", Primes := [ 7, 3, 2, 5 ] )
#! gap> supp( IsomorphismHybridGroup( G^(1,8), opt ) );
#! "C6"
#! @EndExampleSession


#############################################################################
##
##  Example for the manual: a group without small permutation representations
##
#! @Section Hybrid groups without small permutation representations
#! @SectionLabel hybridbenefits
#!   Every faithful permutation representation of the dihedral group <M>S</M>
#!   of order <M>2^{{n+1}}</M> has degree at least <M>2^n</M>, and so has every
#!   faithful permutation representation of a hybrid group defined by a tuple
#!   <M>(P,S,U,f,\alpha)</M>.  In the following example, <M>P=A_5</M>,
#!   <M>U=1</M>, the reflection <C>S.1</C> acts on <M>P</M> as <M>(4,5)</M>,
#!   and the rotations act trivially; this group has a faithful permutation
#!   representation of degree <M>2^n+5</M>.  For <M>n=30</M>, a permutation of
#!   this degree needs about 4 GB of memory if it is encoded naively, as the
#!   list of images of the points with 4 bytes per point, whereas an element of
#!   the hybrid group needs less than 300 bytes, and we can easily compute with
#!   these elements.  Here <C>H.2</C> is a rotation of order <M>2^{{30}}</M>,
#!   and <C>H.32</C> is <M>(1,(1,2,3,4,5))</M>.
#! @BeginExampleSession
#! gap> example := function( n )
#! >      local P, S, U, f;
#! >      P := AlternatingGroup( 5 );
#! >      S := DihedralGroup( IsPcGroup, 2^(n+1) );
#! >      U := TrivialSubgroup( S );
#! >      f := GroupHomomorphismByImages( U, P, [], [] );
#! >      return HybridGroup( P, S, U, f,
#! >                 Concatenation( [ (4,5) ], List( [ 1 .. n ], k -> () ) ) );
#! >    end;;
#! gap> H := example( 30 );
#! <hybrid group of size 128849018880 with 33 generators>
#! gap> Order( H.2 * H.32 ) = 5 * 2^30;
#! true
#! gap> ForAll( List( [ 1 .. 1000 ], i -> Random( H ) ),
#! >            g -> g^Order( g ) = One( H ) );
#! true
#! @EndExampleSession
#!   For small degrees, it is usually better to compute in a permutation group
#!   with the algorithms of &GAP; for permutation groups.
