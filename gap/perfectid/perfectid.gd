#############################################################################
##
##  perfectid.gd                                       nonsolvgrpiso package
##
##  Declarations of the public functions for the identification of perfect
##  groups, and the corresponding parts of the manual (built with
##  makedoc.g): the chapter "Identification of perfect groups" and a section
##  of the chapter "Testing the package"; the order of the chapters is fixed
##  in gap/isom_in_P/nonsolviso_in_P.gd.  Everything else in the package is
##  internal and lives in the nsgi_* namespace.
##
#############################################################################

#! @Chapter Identification of perfect groups

#! @Section Overview
#!   The package provides a fast function <C>PerfectId(P)</C> to identify a
#!   perfect group <M>P</M> of a covered order with a library group
#!   <C>PerfectGroup(n,k)</C> (see <Cite Key="HP89"/>, <Cite Key="Hul22"/>
#!   and <Cite Key="PerfGrp"/>). For covered orders,
#!   <Ref Func="PerfectId"/> returns <C>[n,k]</C> exactly when the input group
#!   <M>P</M> is isomorphic to <C>PerfectGroup(n,k)</C>. It evaluates an adaptive chain
#!   of invariants instead of constructing an explicit isomorphism, except
#!   for 61 groups of order 1966080, where the last step decides between 2
#!   to 4 candidates by an isomorphism test and accepts only a checked
#!   isomorphism. For the following 45 groups <C>PerfectGroup(1966080,k)</C>
#!   it tests isomorphism of Sylow 2-subgroups (a few seconds); the
#!   candidates are the groups with <M>k</M> in
#!   {54, 58}, {63, 73}, {71, 72}, {148, 155}, {151, 161}, {153, 160},
#!   {176, 179}, {197, 200, 205}, {241, 242}, {283, 284}, {518, 519},
#!   {523, 525, 531, 532}, {524, 527}, {526, 528, 529, 534}, {530, 533},
#!   {536, 537}, {542, 545}, {543, 544}, {1673, 1674}, {1681, 1682}.
#!   For the following 16 groups it uses <C>IsomorphismGroups</C> (which
#!   can be slow); the candidates are the groups with <M>k</M> in
#!   {2727, 2728}, {2730, 2732}, {2805, 2806}, {2866, 2867}, {2882, 2883},
#!   {2920, 2921}, {5644, 5647}, {5713, 5716}.
#!   The groups with <M>k</M> in {1539, 1541} and {1660, 1662} are
#!   separated by an invariant (about 2.5 s in total): for a Sylow
#!   2-subgroup <M>S</M>, <M>M = Z(S) \cap \gamma_4(S)</M> and
#!   <M>Q = S/M</M>, the multiset of the orders <M>|Aut(Q/N)|</M>, where
#!   <M>N</M> runs over the subgroups of order 2 of <M>\gamma_3(Q)</M>.
#!   <Ref Func="PerfectIdRange"/> lists the covered orders: currently all
#!   orders below 2000000 are covered
#!   (453 orders and 15768 groups). New orders
#!   will be added in the future.
#!   <P/>
#!   For groups not constructed with <C>PerfectGroup(n,k)</C>, &GAP;'s
#!   <C>PerfectIdentification(P)</C> tests the library groups of order
#!   <M>|P|</M> with <C>IsomorphismGroups</C>, which is generally
#!   ineffective.  For the orders in <Ref Func="PerfectIdRange"/>, the package
#!   therefore installs a method for <C>PerfectIdentification</C> that calls
#!   <Ref Func="PerfectId"/> (Section
#!   <Ref Sect="Section_PerfectIdentification"/>), so there is no need to
#!   choose between the two functions.
#!   <P/>
#!   The method is described in <Cite Key="AD"/>.
#!   <P/>
#!   As an illustration, here are runtimes of the test functions of Section
#!   <Ref Sect="Section_Testing"/> on an Apple M4 with 32 GB of RAM
#!   (&GAP; 4.16.1), which identify a randomly conjugated copy of every
#!   catalogue group.  For the 2520 groups tested by
#!   <Ref Func="PerfectId_DatabaseTest_small"/>, the average time per group
#!   was 45 ms, and the slowest group took 461 ms.  For the orders 245760,
#!   344064, 491520, 688128, 983040 and 1376256, tested by
#!   <Ref Func="PerfectId_DatabaseTest_large"/>, the average, median and
#!   maximal times per group were 236, 178 and 1030 ms; 147, 118 and
#!   879 ms; 376, 295 and 1942 ms; 208, 176 and 1054 ms; 538, 375 and
#!   3748 ms; and 288, 262 and 1674 ms.  For the order 1966080, without the
#!   16 groups that need <C>IsomorphismGroups</C> (see Section
#!   <Ref Sect="Section_HowItWorks"/>), they were 1679, 640 and 63869 ms.

#! @Section How PerfectId works
#! @SectionLabel HowItWorks
#!   Let <M>P</M> be a perfect group of order <M>n</M> in
#!   <Ref Func="PerfectIdRange"/>, and let <M>N</M> be the number of perfect
#!   groups of order <M>n</M> in the library.
#!   <List>
#!   <Item>
#!     If <M>N=1</M> (this holds for 238 of the 453 orders), the answer is
#!     <C>[n,1]</C>; no invariant needs to be computed.
#!   </Item>
#!   <Item>
#!     Otherwise the package contains a decision tree for order <M>n</M>,
#!     computed in advance from the groups <C>PerfectGroup(n,1)</C>, ...,
#!     <C>PerfectGroup(n,N)</C>.  Each inner node of the tree names an
#!     isomorphism invariant and stores the values of this invariant for the
#!     library groups below the node; these values are pairwise different and
#!     each value has a child node.  Each leaf is a number <M>k</M>.
#!   </Item>
#!   <Item>
#!     Starting at the root, <Ref Func="PerfectId"/> evaluates the invariant
#!     of the current node for <M>P</M>, looks up the result among the stored
#!     values, and moves to the corresponding child.  When a leaf <M>k</M> is
#!     reached, the answer is <C>[n,k]</C>.
#!   </Item>
#!   </List>
#!   This is correct because the library is complete for order <M>n</M>:
#!   <M>P</M> is isomorphic to exactly one group <C>PerfectGroup(n,k)</C>, and
#!   all invariants take the same value on isomorphic groups.  Hence at every
#!   node the value for <M>P</M> equals the value stored for
#!   <C>PerfectGroup(n,k)</C>, and the walk follows the path of this group to
#!   its leaf.  The trees store the complete values (not hash values), so an
#!   unexpected value is always detected.  In this case the walk continues in
#!   the fallback subtree of the node, if there is one (see below), and
#!   otherwise <Ref Func="PerfectId"/> returns <K>fail</K>.
#!   <P/>
#!   The invariants are structural data that are cheap to compute compared
#!   with an isomorphism test, for example the order and the
#!   <C>IdGroup</C> of the centre, the element orders and sizes of the
#!   conjugacy classes (or only the sizes of the classes of involutions, which
#!   can be computed from a Sylow <M>2</M>-subgroup), the class profiles of
#!   quotients by characteristic central subgroups, the order of
#!   <M>[Soc(P),P]</M>, and several invariants of a Sylow <M>2</M>-subgroup
#!   <M>S</M>, such as its conjugacy classes with their centralisers, its
#!   Frattini series, and <M>|Aut(S)|</M>.  Except for the seven orders
#!   245760, 344064, 491520, 688128, 983040, 1376256 and 1966080, altogether
#!   46 invariants are used.  The trees are
#!   cost-sensitive: at each node the invariant was chosen to keep the expected
#!   runtime low, so that expensive invariants are only evaluated for small
#!   sets of candidates.  Most of these trees have depth one or two; the
#!   deepest trees, for the orders 122880 (258 groups) and 1843200 (113
#!   groups), have depth five.
#!   <P/>
#!   The trees for the seven orders above are larger (131 to 3474 nodes,
#!   depth five to nine) and use more than 90 invariants.  Some of these invariants
#!   are recursive: they identify smaller sections with
#!   <Ref Func="PerfectId"/> itself, for example the quotients <M>P/N</M> by
#!   the minimal normal subgroups or by central subgroups <M>N</M>, and the
#!   perfect residua of the maximal subgroups.  For the order 1966080 the
#!   trees also use the following invariant: let <M>S</M> be a Sylow
#!   <M>2</M>-subgroup, <M>L=N_P(S)</M>, and <M>t</M> of order <M>3</M>
#!   generating a Sylow <M>3</M>-subgroup of <M>L</M>; the value is the
#!   multiset of <M>[|H|, |N_L(H)|]</M>, where <M>H</M> runs over the
#!   subgroups <M>\langle a, a^t\rangle</M> of <M>S</M> with <M>a</M> of
#!   order <M>4</M> and <M>a a^t a^{t^2}=1</M>.
#!   <P/>
#!   Seven nodes, for 16 groups of the orders 7200, 61440, 122880 and
#!   172032, use the standard presentation of a Sylow <M>2</M>-subgroup
#!   computed by the <Package>ANUPQ</Package> package <Cite Key="ANUPQ"/>; two
#!   <M>2</M>-groups are isomorphic if and only if their standard
#!   presentations agree.  If <Package>ANUPQ</Package> is not available, if
#!   its <C>pq</C> program fails, or if it returns a code that is not stored
#!   in the tree (for example with a later version of <Package>ANUPQ</Package>),
#!   these nodes use the invariants of an older version of the tree instead,
#!   which identify the same groups, but more slowly.  The node that
#!   separates the groups 3 and 4 of order 122880 also keeps its previous
#!   invariant as such a fallback.  The trees of the orders 344064, 688128,
#!   983040, 1376256 and 1966080 also use the standard presentation; most of
#!   these nodes have no fallback, so if the <C>pq</C> program fails there,
#!   <Ref Func="PerfectId"/> repeats the walk once with a new copy of
#!   <M>P</M> and otherwise returns <K>fail</K>.
#!   <P/>
#!   The invariants are computed in a permutation representation: groups
#!   that are not permutation groups (for example matrix groups or finitely
#!   presented groups) are first converted with <C>IsomorphismPermGroup</C>,
#!   and permutation groups of degree more than 10000 (for example regular
#!   representations) are first replaced by an isomorphic permutation group of
#!   smaller degree, using <C>SmallerDegreePermutationRepresentation</C>.

#! @Section The functions PerfectId and PerfectIdRange

#! @Arguments P[, options]
#! @Returns the pair <C>[n,k]</C> such that <A>P</A> is isomorphic to
#!   <C>PerfectGroup(n,k)</C>, or <K>fail</K>
#! @Description
#!   Identifies the finite perfect group <A>P</A> in the library of perfect
#!   groups, provided that <M>n=|P|</M> is one of the orders returned by
#!   <Ref Func="PerfectIdRange"/>; otherwise <K>fail</K> is returned.
#!   <P/>
#!   If it is not yet known whether <A>P</A> is perfect, then this is tested
#!   first with <C>IsPerfectGroup(P)</C> (unless the option
#!   <C>IsPerfect</C> below is given).  If <A>P</A> is not perfect, then
#!   <K>fail</K> is returned.
#!   <P/>
#!   A successful identification is stored in the attribute
#!   <C>PerfectIdentification(P)</C>.  If this attribute is already known,
#!   for example for groups constructed with <C>PerfectGroup(n,k)</C> or if
#!   <A>P</A> has been identified before, then its value is returned
#!   immediately.
#!   <P/>
#!   The optional record <A>options</A> may have the following components.
#!   <List>
#!   <Mark><C>IsPerfect := true</C></Mark>
#!   <Item>
#!     The caller guarantees that <A>P</A> is perfect; this is not checked.
#!     If <A>P</A> is not perfect, then the result is undefined.
#!   </Item>
#!   <Mark><C>return_record := true</C></Mark>
#!   <Item>
#!     Return a record with the components <C>status</C>, <C>order</C>,
#!     <C>identifier</C> (the result described above), <C>stages</C> (the
#!     list of pairs <C>[name, runtime]</C> of the invariants that were
#!     evaluated, with their runtimes in milliseconds) and
#!     <C>runtime_ms</C>.  These runtimes are wall-clock times, so that they
#!     include the time of the external <C>pq</C> program of <Package>ANUPQ</Package>.
#!     The status is one of the following strings:
#!     <C>"identified"</C> (identified by the method of Section
#!     <Ref Sect="Section_HowItWorks"/>), <C>"stored"</C> (the attribute
#!     <C>PerfectIdentification</C> was already known), <C>"not_perfect"</C>
#!     (<A>P</A> is not perfect), <C>"order_not_covered"</C> (<M>|P|</M> is
#!     not in <Ref Func="PerfectIdRange"/>) or <C>"no_match"</C> (an
#!     invariant took a value that is not stored in the decision tree; this
#!     cannot happen for perfect groups of a covered order).
#!   </Item>
#!   </List>
DeclareGlobalFunction("PerfectId");

#!   In the following example, the affine group <M>ASL(3,2)=2^3:SL(3,2)</M> is
#!   identified as the first perfect group of order 1344, and
#!   <M>3^4:SL(2,9)</M>, a group of order 58320, as the second perfect group
#!   of its order.  The symmetric group of degree 5 is not perfect.
#! @BeginExampleSession
#! gap> G := SemidirectProduct(SL(3,2), GF(2)^3);;
#! gap> IsPerfectGroup(G);
#! true
#! gap> PerfectId(G);
#! [ 1344, 1 ]
#! gap> H := SemidirectProduct(SL(2,9), GF(9)^2);;
#! gap> PerfectId(H);
#! [ 58320, 2 ]
#! gap> S := SymmetricGroup(5);;
#! gap> PerfectId(S);
#! fail
#! gap> IsPerfectGroup(S);
#! false
#! @EndExampleSession
#!   The next example shows the runtime (in milliseconds) for an isomorphic
#!   copy of a library group of order 122880, and
#!   that the identifier is stored: the second call of
#!   <Ref Func="PerfectId"/> and the call of <C>PerfectIdentification</C> only
#!   look up the stored attribute.  The exact timings depend on the machine.
#! @BeginLogSession
#! gap> P := PerfectGroup(122880, 3);;
#! gap> HasPerfectIdentification(P);  # the library stores the identifier
#! true
#! gap> G := Group(GeneratorsOfGroup(P));;  # a copy without stored attributes
#! gap> HasPerfectIdentification(G);
#! false
#! gap> IsPerfectGroup(G);
#! true
#! gap> PerfectId(G); time;
#! [ 122880, 3 ]
#! 50
#! gap> HasPerfectIdentification(G);
#! true
#! gap> PerfectId(G); time;
#! [ 122880, 3 ]
#! 0
#! gap> PerfectIdentification(G); time;
#! [ 122880, 3 ]
#! 0
#! @EndLogSession
#!   With <C>return_record := true</C> one can see which invariants were
#!   evaluated and how long they took.  For a copy of
#!   <C>PerfectGroup(172032,56)</C>, a profile of the
#!   abelian normal subgroups and the class profiles of the central quotients
#!   leave two candidates, <C>PerfectGroup(172032,56)</C> and
#!   <C>PerfectGroup(172032,59)</C>, which are then distinguished by the
#!   standard presentations of their Sylow <M>2</M>-subgroups, computed with
#!   <Package>ANUPQ</Package> (without <Package>ANUPQ</Package>, the indices
#!   of the subgroups returned by <C>LowLayerSubgroups(P,3)</C> are used,
#!   which takes about one second).
#! @BeginLogSession
#! gap> G := Group(GeneratorsOfGroup(PerfectGroup(172032, 56)));;
#! gap> r := PerfectId(G, rec(IsPerfect := true, return_record := true));;
#! gap> r.identifier; r.status; r.runtime_ms;
#! [ 172032, 56 ]
#! "identified"
#! 209
#! gap> r.stages;
#! [ [ "normal_abelian_subgroup_profile", 35 ],
#!   [ "central_quotient_class_profiles", 58 ], [ "sylow2_standard_code", 116 ] ]
#! @EndLogSession

#! @Arguments
#! @Returns a sorted list of integers
#! @Description
#!   Returns the list of orders <M>n</M> for which <Ref Func="PerfectId"/>
#!   identifies every perfect group of order <M>n</M>.  At the moment, these
#!   are all orders <M>n &lt; 2000000</M> for which the library of perfect
#!   groups contains a group of order <M>n</M>.
DeclareGlobalFunction("PerfectIdRange");

#! @BeginExampleSession
#! gap> orders := PerfectIdRange();;
#! gap> Length(orders);
#! 453
#! gap> orders{[1..10]};
#! [ 1, 60, 120, 168, 336, 360, 504, 660, 720, 960 ]
#! gap> Sum(orders, NrPerfectGroups);
#! 15768
#! gap> Maximum(List(orders, NrPerfectGroups));
#! 7344
#! gap> Filtered(orders, n -> NrPerfectGroups(n) >= 50);
#! [ 61440, 86016, 122880, 172032, 245760, 344064, 491520, 688128, 737280, 
#!   983040, 1290240, 1376256, 1843200, 1966080 ]
#! @EndExampleSession

#! @Section A new method for PerfectIdentification
#! @SectionLabel PerfectIdentification
#!   The package installs a method for the attribute
#!   <C>PerfectIdentification</C> of the library of perfect groups.  For a
#!   perfect group <M>P</M> whose order lies in <Ref Func="PerfectIdRange"/>,
#!   this method calls <C>PerfectId(P)</C>; the result is stored as the
#!   attribute value as usual.  For all other groups, &GAP;'s original
#!   method is used, which tests isomorphism with the library groups of the
#!   same order.  For groups constructed with <C>PerfectGroup(n,k)</C>, the
#!   identifier is already stored and no method is called.
#! @BeginExampleSession
#! gap> G := Group(GeneratorsOfGroup(PerfectGroup(30720, 20)));;
#! gap> PerfectIdentification(G);
#! [ 30720, 20 ]
#! gap> PerfectId(G, rec(return_record := true)).status;
#! "stored"
#! @EndExampleSession

#! @Chapter Testing the package

#! @Section Testing PerfectId
#! @SectionLabel Testing

#!   There are two test functions for <Ref Func="PerfectId"/>:
#!   <Ref Func="PerfectId_DatabaseTest_large"/> tests the six orders
#!   245760, 344064, 491520, 688128, 983040 and 1376256, which have many
#!   perfect groups (582, 291, 1004, 508, 1880 and 1639) and have separate
#!   decision trees (the order 1966080, with 7344 groups and a separate
#!   decision tree, is tested only if it is given in the argument), and
#!   <Ref Func="PerfectId_DatabaseTest_small"/> tests all other orders in
#!   <Ref Func="PerfectIdRange"/>.  Note that
#!   <Ref Func="PerfectId_DatabaseTest_small"/> takes a few minutes,
#!   <Ref Func="PerfectId_DatabaseTest_large"/> about half an hour, and
#!   <C>PerfectId_DatabaseTest_large([1966080])</C> several hours.

#! @Arguments [orders]
#! @Returns <K>true</K> if all identifications are correct, <K>false</K>
#!   otherwise
#! @Description
#!   Runs over all orders <M>n</M> in <Ref Func="PerfectIdRange"/> except for
#!   245760, 344064, 491520, 688128, 983040, 1376256 and 1966080 (or over the list
#!   <A>orders</A>) and
#!   over all <M>k</M>, and identifies a random conjugate of each library
#!   group <C>PerfectGroup(n,k)</C>.
#!   <P/>
#!   The test groups are constructed as follows.  The library group
#!   <C>PerfectGroup(n,k)</C> is a permutation group, say of degree
#!   <M>d</M>.  Its generators are conjugated by a random element of the
#!   symmetric group of degree <M>d</M>, and the test group <M>G</M> is the
#!   group generated by the conjugated generators.  Thus <M>G</M> is a
#!   permutation group of the same degree as the library group, and no
#!   attributes are stored for <M>G</M> (in particular, not the identifier
#!   <C>PerfectIdentification</C>).  Then <C>IsPerfectGroup(G)</C> is set to
#!   <K>true</K>, and only the call <C>PerfectId(G)</C> is timed.
#!   <P/>
#!   A line is printed for every order, and a warning for every wrong
#!   identification.  At the end, the function prints the number of wrong
#!   identifications, the average runtime per group, and the 30 slowest
#!   groups with their (wall-clock) runtimes.  On an Apple M4, the full test
#!   takes about 3 minutes.
DeclareGlobalFunction("PerfectId_DatabaseTest_small");

#!   For example, for the orders 960, 7680 and 15360:
#! @BeginLogSession
#! gap> PerfectId_DatabaseTest_small([960, 7680, 15360]);
#! order 960 with 2 groups
#! order 7680 with 5 groups
#! order 15360 with 7 groups
#!
#! 14 groups, 0 wrong identifications
#! average time per group: 13 ms
#! average time per group, orders with more than one group: 13 ms
#! the 14 slowest groups:
#!   1.  [ 15360, 6 ]        22 ms
#!   2.  [ 15360, 7 ]        22 ms
#!   3.  [ 15360, 3 ]        20 ms
#!   4.  [ 15360, 5 ]        20 ms
#!   5.  [ 15360, 4 ]        15 ms
#!   6.  [ 7680, 1 ]         14 ms
#!   7.  [ 7680, 2 ]         14 ms
#!   8.  [ 7680, 3 ]         14 ms
#!   9.  [ 7680, 5 ]         12 ms
#!  10.  [ 7680, 4 ]         11 ms
#!  11.  [ 960, 1 ]           9 ms
#!  12.  [ 960, 2 ]           7 ms
#!  13.  [ 15360, 1 ]         3 ms
#!  14.  [ 15360, 2 ]         3 ms
#! true
#! @EndLogSession

#! @Arguments [orders]
#! @Returns <K>true</K> if all identifications are correct, <K>false</K>
#!   otherwise
#! @Description
#!   The same as <Ref Func="PerfectId_DatabaseTest_small"/>, for the six
#!   orders 245760, 344064, 491520, 688128, 983040 and 1376256, which have
#!   many perfect groups (or for the list <A>orders</A>, which may contain
#!   1966080); in addition, the average,
#!   median and maximal runtime is printed for every order.
DeclareGlobalFunction("PerfectId_DatabaseTest_large");

#!   The folder <F>tst</F> of the package contains further benchmarking
#!   functions that are useful for debugging and runtime comparisons; see
#!   the file <F>tst/benchmarks.g</F>.
