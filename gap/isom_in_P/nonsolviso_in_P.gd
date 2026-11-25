#############################################################################
##
##  nonsolviso_in_P.gd                                 nonsolvgrpiso package
##
##  Declarations of the isomorphism tests for non-solvable groups whose
##  perfect residuum lies in the class \mathcal{P}, and the corresponding
##  chapters of the manual (built with makedoc.g).  This file also fixes the
##  order of the chapters; gap/perfectid/perfectid.gd adds the sections of
##  the chapters "Identification of perfect groups" and "Testing the
##  package".  Everything else in the package is internal and lives in the
##  nsgi_* namespace.
##
#############################################################################

#! @Chapter Introduction
#! @ChapterLabel intro

#! @Section Overview
#! @SectionLabel Overview
#!   This package will contain functions for constructive and
#!   non-constructive isomorphism testing of finite non-solvable groups.
#!   Groups whose perfect residuum lies in the class &calP; defined in
#!   Section <Ref Sect="Section_classP"/> are treated differently from other
#!   non-solvable groups, because this class of groups allows us to use
#!   particularly effective algorithms.  Currently, the functionality of the
#!   package includes:
#!   <Enum>
#!   <Item>
#!     <E>Identification of perfect groups</E>
#!     (Chapter <Ref Chap="Chapter_perfectid"/>):
#!     <Ref Func="PerfectId"/> is a non-constructive identification test
#!     for perfect groups; it identifies every perfect group of order less
#!     than <M>2000000</M>, except for the ten orders 245760, 344064,
#!     491520, 688128, 737280, 983040, 1290240, 1376256, 1843200 and
#!     1966080, with a group in the library of perfect groups
#!     <Cite Key="HP89"/>, <Cite Key="Hul22"/>.
#!   </Item>
#!   <Item>
#!     <E>Non-constructive isomorphism testing for perfect residua in
#!     &calP;</E>
#!     (Chapter <Ref Chap="Chapter_noncons"/>):
#!     <Ref Func="IsIsomorphicNonsolvableGroups_inP"/> decides whether two
#!     non-solvable groups whose perfect residua lie in the class &calP; of
#!     Section <Ref Sect="Section_classP"/> are isomorphic.  This requires
#!     that the perfect residua can be identified, either as
#!     <M>PSL(2,p)</M> or <M>SL(2,p)</M>, or by (1).
#!   </Item>
#!   <Item>
#!     <E>Constructive isomorphism testing for perfect residua in
#!     &calP;</E>
#!     (Chapter <Ref Chap="Chapter_cons"/>):
#!     <Ref Func="IsomorphismNonsolvableGroups_inP"/> constructs an
#!     isomorphism between two non-solvable groups whose perfect residua
#!     lie in &calP;, if the groups are isomorphic.
#!   </Item>
#!   </Enum>
#!   Future versions will deal with groups whose perfect residuum lies
#!   outside &calP;.  The algorithms are described in <Cite Key="AD"/>.
#!   <P/>
#!   All other functions and variables of the package are internal; their
#!   names start with <C>nsgi_</C>.
#!   <P/>
#!   The final code has been refactored, improved, and tested with Claude
#!   Pro; this manual has also been created with the assistance of Claude
#!   Pro.

#! @Section The class of perfect groups
#! @SectionLabel classP
#!   An <E>outer involution</E> of a group <M>P</M> is an involution in
#!   <M>Aut(P)\setminus Inn(P)</M>.  The class &calP; consists
#!   of the perfect groups <M>P\neq 1</M> with <M>|Z(P)|\leq 2</M> and
#!   <M>Aut(P)=\langle Inn(P),t\rangle</M> for an outer involution <M>t</M>
#!   or <M>t=1</M>, such that all outer involutions of <M>P</M> are
#!   conjugate under <M>Inn(P)</M>; see <Cite Key="AD"/>.
#!   <P/>
#!   For every prime <M>p&gt;3</M>, the groups <M>PSL(2,p)</M> and
#!   <M>SL(2,p)</M> lie in &calP;.  By a theorem of Herzog
#!   <Cite Key="Her69"/>, they are the only perfect groups of their orders
#!   <M>p(p^2-1)/2</M> and <M>p(p^2-1)</M>, so they are identified by their
#!   order, for every prime <M>p&gt;3</M>.  Moreover, they can be identified
#!   constructively, that is, an isomorphism to <M>PSL(2,p)</M> or
#!   <M>SL(2,p)</M> can be constructed, with the <Package>recog</Package>
#!   package <Cite Key="recog"/>.  For the perfect groups of order less
#!   than 245760, the package stores whether they lie in
#!   &calP;: 74 of the 1064 perfect groups of order <M>1&lt;n&lt;245760</M>
#!   lie in &calP;, and 35 of these are isomorphic to <M>PSL(2,p)</M> or
#!   <M>SL(2,p)</M>.
#!   <P/>
#!   The vast majority of non-solvable groups of a given order have a
#!   perfect residuum in &calP;; for example, more than <M>97</M>% of the
#!   non-solvable groups of order <M>60\cdot 2^k</M> for <M>k=4,\ldots,9</M>
#!   have perfect residuum <M>A_5\cong PSL(2,5)</M> or <M>SL(2,5)</M>.

#! @Chapter Identification of perfect groups
#! @ChapterLabel perfectid
#!   This chapter describes item (1) of Section
#!   <Ref Sect="Section_Overview"/>: the identification of perfect groups
#!   with <Ref Func="PerfectId"/>.

#! @Chapter Non-constructive isomorphism testing for perfect residua in &calP;
#! @ChapterLabel noncons
#!   This chapter describes item (2) of Section
#!   <Ref Sect="Section_Overview"/>.

#! @Section The non-constructive isomorphism test

#! @Arguments G1, G2
#! @Returns <K>true</K> or <K>false</K>, or <K>fail</K>
#! @Description
#!   For non-solvable groups <A>G1</A> and <A>G2</A>, this function
#!   returns <K>true</K> if <A>G1</A> and <A>G2</A> are isomorphic and
#!   <K>false</K> otherwise.  It returns <K>fail</K> (unsupported) if a
#!   perfect residuum of <A>G1</A> or <A>G2</A> cannot be identified (that
#!   is, it is neither <M>PSL(2,p)</M> nor <M>SL(2,p)</M>, and its order is
#!   not in <Ref Func="PerfectIdRange"/>), or if it does not lie in the
#!   class &calP; of Section <Ref Sect="Section_classP"/>.
#!   <P/>
#!   This is the non-constructive isomorphism test of <Cite Key="AD"/>: no
#!   isomorphism between <A>G1</A> and <A>G2</A> or between their perfect
#!   residua is constructed.  The groups can be given in any representation
#!   for which &GAP; can compute <C>IsomorphismPermGroup</C>.
DeclareGlobalFunction( "IsIsomorphicNonsolvableGroups_inP" );

#!   The following groups of order <M>7680</M> have perfect residuum
#!   <M>A_5</M> (on the points <M>1,\ldots,5</M>).  The test takes a few
#!   milliseconds, whereas <C>IsomorphismGroups(G1, G3)</C> did not finish
#!   within ten minutes.
#! @BeginExampleSession
#! gap> grp := v -> Group( (4,5)^v[1] * (8,9,10,11),
#! >        (4,5)^v[2] * (12,13,14,15), (4,5)^v[3] * (16,17,18,19),
#! >        (4,5)^v[4] * (6,7), (8,10)(9,11), (12,14)(13,15),
#! >        (16,18)(17,19), (1,2,3,4,5), (3,4,5) );;
#! gap> G1 := grp( [0,0,1,0] );; G2 := grp( [0,0,1,1] );;
#! gap> G3 := grp( [0,1,0,0] );;
#! gap> Size( G1 );
#! 7680
#! gap> PerfectResiduum( G1 ) = AlternatingGroup( 5 );
#! true
#! gap> IsIsomorphicNonsolvableGroups_inP( G1, G2 );
#! false
#! gap> IsIsomorphicNonsolvableGroups_inP( G1, G3 );
#! true
#! @EndExampleSession

#! @Chapter Constructive isomorphism testing for perfect residua in &calP;
#! @ChapterLabel cons
#!   This chapter describes item (3) of Section
#!   <Ref Sect="Section_Overview"/>.

#! @Section The constructive isomorphism test

#! @Arguments G1, G2
#! @Returns an isomorphism from <A>G1</A> to <A>G2</A>, or <K>false</K>, or
#!   <K>fail</K>
#! @Description
#!   For non-solvable groups <A>G1</A> and <A>G2</A>, this function
#!   returns an isomorphism from <A>G1</A> to <A>G2</A> if the groups are
#!   isomorphic, and <K>false</K> otherwise.  It returns <K>fail</K>
#!   (unsupported) if a perfect residuum does not lie in the class
#!   &calP; of Section <Ref Sect="Section_classP"/>.
#!   <P/>
#!   This is the constructive isomorphism test of <Cite Key="AD"/>.  It is
#!   fast if the perfect residua are <M>PSL(2,p)</M> or <M>SL(2,p)</M>, and
#!   can be slow otherwise.  If a perfect residuum cannot be identified
#!   (that is, it is neither <M>PSL(2,p)</M> nor <M>SL(2,p)</M>, and its
#!   order is not in <Ref Func="PerfectIdRange"/>), then the function prints
#!   the warning <C>warning: fallback branch, likely to be slow</C> and
#!   continues with a slower method.
DeclareGlobalFunction( "IsomorphismNonsolvableGroups_inP" );

#!   For the groups of the example in Chapter
#!   <Ref Chap="Chapter_noncons"/>, we check that the result is an
#!   isomorphism: <C>GroupHomomorphismByImages</C> returns <K>fail</K> if the
#!   images of the generators do not define a homomorphism.
#! @BeginExampleSession
#! gap> grp := v -> Group( (4,5)^v[1] * (8,9,10,11),
#! >        (4,5)^v[2] * (12,13,14,15), (4,5)^v[3] * (16,17,18,19),
#! >        (4,5)^v[4] * (6,7), (8,10)(9,11), (12,14)(13,15),
#! >        (16,18)(17,19), (1,2,3,4,5), (3,4,5) );;
#! gap> G1 := grp( [0,0,1,0] );; G2 := grp( [0,0,1,1] );;
#! gap> G3 := grp( [0,1,0,0] );;
#! gap> iso := IsomorphismNonsolvableGroups_inP( G1, G3 );;
#! gap> gens := GeneratorsOfGroup( G1 );;
#! gap> hom := GroupHomomorphismByImages( G1, G3, gens,
#! >              List( gens, g -> Image( iso, g ) ) );;
#! gap> hom <> fail and IsBijective( hom );
#! true
#! gap> IsomorphismNonsolvableGroups_inP( G1, G2 );
#! false
#! @EndExampleSession
#!   The perfect residuum of the next group is the Mathieu group
#!   <M>M_{23}</M>, which lies in &calP; (since
#!   <M>Out(M_{23})=1</M>), but whose order is not in
#!   <Ref Func="PerfectIdRange"/>.
#! @BeginExampleSession
#! gap> M := DirectProduct( MathieuGroup( 23 ),
#! >                        CyclicGroup( IsPermGroup, 2 ) );;
#! gap> IsIsomorphicNonsolvableGroups_inP( M, M^(1,2) );
#! fail
#! gap> iso := IsomorphismNonsolvableGroups_inP( M, M^(1,2) );;
#! warning: fallback branch, likely to be slow
#! gap> gens := GeneratorsOfGroup( M );;
#! gap> hom := GroupHomomorphismByImages( M, M^(1,2), gens,
#! >              List( gens, g -> Image( iso, g ) ) );;
#! gap> hom <> fail and IsBijective( hom );
#! true
#! @EndExampleSession

#! @Chapter Testing the package
#! @ChapterLabel testing

#! @Section The test files
#!   The folder <F>tst</F> of the package contains the following test files.
#!   <List>
#!   <Mark><F>isom_in_P.tst</F></Mark>
#!   <Item>
#!     Tests of <Ref Func="IsIsomorphicNonsolvableGroups_inP"/> and
#!     <Ref Func="IsomorphismNonsolvableGroups_inP"/>: both functions are
#!     compared on pairs of isomorphic and non-isomorphic groups, including
#!     groups with <M>G=PC_G(P)</M> and <M>G&gt;PC_G(P)</M>, perfect
#!     residua <M>PSL(2,p)</M> and <M>SL(2,p)</M>, perfect residua outside
#!     &calP;, and perfect residua that cannot be identified.  Every map
#!     returned by <Ref Func="IsomorphismNonsolvableGroups_inP"/> is checked
#!     to be an isomorphism, by computing it as a homomorphism from the
#!     images of the generators with <C>GroupHomomorphismByImages</C> (which
#!     verifies that it is a homomorphism) and testing that it is bijective.
#!   </Item>
#!   <Mark><F>perfectid.tst</F></Mark>
#!   <Item>
#!     Tests of <Ref Func="PerfectId"/> and <Ref Func="PerfectIdRange"/>.
#!   </Item>
#!   <Mark><F>nonsolvgrpiso*.tst</F></Mark>
#!   <Item>
#!     The examples of this manual, extracted by <F>makedoc.g</F>.
#!   </Item>
#!   </List>
#!   A single test file is run with &GAP;'s function <C>Test</C>, for
#!   example the tests of the isomorphism tests (about 3 seconds):
#! @BeginLog
#! gap> LoadPackage("nonsolvgrpiso");;
#! gap> Test(Filename(DirectoriesPackageLibrary("nonsolvgrpiso", "tst"),
#! >                  "isom_in_P.tst"));
#! true
#! @EndLog
#!   <C>Test</C> returns <K>true</K> if every input in the file produces the
#!   stored output; otherwise it prints the differences and returns
#!   <K>false</K>.  All test files are run with <C>TestDirectory</C> (about
#!   15 seconds):
#! @BeginLog
#! gap> TestDirectory(DirectoriesPackageLibrary("nonsolvgrpiso", "tst"));
#! @EndLog
#!   The file <F>tst/testall.g</F> also runs all test files, but it is meant
#!   for automatic testing and quits &GAP; afterwards; so reading it, or
#!   calling <C>TestPackage("nonsolvgrpiso")</C>, ends the &GAP; session.  It
#!   can be started from a terminal in the folder of the package with
#!   <C>gap -q tst/testall.g</C>.  For the full test of
#!   <Ref Func="PerfectId"/>, see Section <Ref Sect="Section_Testing"/>.
