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
#!   of invariants instead of constructing an explicit isomorphism.
#!   <Ref Func="PerfectIdRange"/> lists the covered orders: currently all
#!   orders below 2000000 are covered, except for the three orders 983040,
#!   1376256 and 1966080 (450 orders and 4905 groups). New orders
#!   will be added in the future.
#!   <P/>
#!   To obtain stable statistics, here are median timings on the whole perfect
#!   group catalogue (on an Apple M4 with 32 GB of RAM, &GAP; 4.16.1):
#!   <Table Align="|l|r|r|r|r|r|r|r|">
#!   <HorLine/>
#!   <Row><Item>Order</Item><Item>43008</Item><Item>61440</Item>
#!   <Item>86016</Item><Item>122880</Item><Item>172032</Item>
#!   <Item>230400</Item><Item>Other</Item></Row>
#!   <HorLine/>
#!   <Row><Item>Median time</Item><Item>23 ms</Item>
#!   <Item>33 ms</Item><Item>45 ms</Item><Item>86 ms</Item>
#!   <Item>90 ms</Item><Item>29 ms</Item><Item>19 ms</Item></Row>
#!   <HorLine/>
#!   </Table>
#!   The medians are taken over ten runs through the catalogue, each with a
#!   randomly conjugated copy of every catalogue group, to remove
#!   pre-knowledge of the group structure; the column <Q>Other</Q> pools the
#!   remaining 440 orders. The benchmarking functions in the
#!   <F>tst</F> folder of the package (Section <Ref Sect="Section_Testing"/>)
#!   recompute this table on your machine.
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
#!   <C>PerfectId</C> usually identifies a group of a covered order in less
#!   than half a second; in a full run of <Ref Func="PerfectId_DatabaseTest_small"/>
#!   on the machine above, the average time per group was 45 ms, and the
#!   slowest group took about 0.4 seconds.
#!   <P/>
#!   The following table compares <C>PerfectId</C> with &GAP;'s original
#!   method for <C>PerfectIdentification</C>, which tests
#!   <C>IsomorphismGroups(P, PerfectGroup(n,l))</C> for
#!   <M>l=N,N-1,\ldots</M> until it finds the group, where <M>N</M> is the
#!   number of perfect groups of order <M>n=|P|</M>.  For each order, both
#!   methods were timed on the machine above on randomly conjugated copies
#!   of 20 randomly chosen catalogue groups (all 7 groups for order 15360).
#!   The table shows the median, smallest and largest speed-up factor
#!   (&GAP; runtime divided by <C>PerfectId</C> runtime), rounded to two
#!   significant digits.  The factor depends strongly on the group, since
#!   for <C>PerfectGroup(n,k)</C> the original method needs about
#!   <M>N-k</M> isomorphism tests.  For order 172032, one comparison was
#!   stopped after 55 minutes; it is counted with a factor of more than
#!   7000.
#!   <Table Align="|l|r|r|r|r|r|r|r|">
#!   <HorLine/>
#!   <Row><Item>Order</Item><Item>15360</Item><Item>30720</Item>
#!   <Item>43008</Item><Item>61440</Item><Item>86016</Item>
#!   <Item>122880</Item><Item>172032</Item></Row>
#!   <HorLine/>
#!   <Row><Item>Median</Item><Item>67</Item>
#!   <Item>470</Item><Item>230</Item><Item>1800</Item>
#!   <Item>320</Item><Item>2000</Item><Item>780</Item></Row>
#!   <Row><Item>Smallest</Item><Item>20</Item>
#!   <Item>37</Item><Item>95</Item><Item>270</Item>
#!   <Item>62</Item><Item>180</Item><Item>57</Item></Row>
#!   <Row><Item>Largest</Item><Item>2200</Item>
#!   <Item>3500</Item><Item>2300</Item><Item>17000</Item>
#!   <Item>4500</Item><Item>10000</Item><Item>&gt;7000</Item></Row>
#!   <HorLine/>
#!   </Table>
#!   The benchmarking functions in the <F>tst</F> folder of the package
#!   compare the two methods for a specific group on your machine.

#! @Section How PerfectId works
#! @SectionLabel HowItWorks
#!   Let <M>P</M> be a perfect group of order <M>n</M> in
#!   <Ref Func="PerfectIdRange"/>, and let <M>N</M> be the number of perfect
#!   groups of order <M>n</M> in the library.
#!   <List>
#!   <Item>
#!     If <M>N=1</M> (this holds for 238 of the 450 orders), the answer is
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
#!   Frattini series, and <M>|Aut(S)|</M>.  Altogether 46 invariants are
#!   used.  The trees are
#!   cost-sensitive: at each node the invariant was chosen to keep the expected
#!   runtime low, so that expensive invariants are only evaluated for small
#!   sets of candidates.  Most trees have depth one or two; the deepest
#!   trees, for the orders 122880 (258 groups) and 1843200 (113 groups),
#!   have depth five.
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
#!   invariant as such a fallback.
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
#!   groups contains a group of order <M>n</M>, except for the three orders
#!   983040, 1376256 and 1966080.
DeclareGlobalFunction("PerfectIdRange");

#! @BeginExampleSession
#! gap> orders := PerfectIdRange();;
#! gap> Length(orders);
#! 450
#! gap> orders{[1..10]};
#! [ 1, 60, 120, 168, 336, 360, 504, 660, 720, 960 ]
#! gap> Sum(orders, NrPerfectGroups);
#! 4905
#! gap> Maximum(List(orders, NrPerfectGroups));
#! 1004
#! gap> Filtered(orders, n -> NrPerfectGroups(n) >= 50);
#! [ 61440, 86016, 122880, 172032, 245760, 344064, 491520, 688128, 737280, 
#!   1290240, 1843200 ]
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
#!   <Ref Func="PerfectId_DatabaseTest_large"/> tests the four orders
#!   245760, 344064, 491520 and 688128, which have many perfect groups (582,
#!   291, 1004 and 508), and <Ref Func="PerfectId_DatabaseTest_small"/>
#!   tests all other orders in <Ref Func="PerfectIdRange"/>.

#! @Arguments [orders]
#! @Returns <K>true</K> if all identifications are correct, <K>false</K>
#!   otherwise
#! @Description
#!   Runs over all orders <M>n</M> in <Ref Func="PerfectIdRange"/> except for
#!   245760, 344064, 491520 and 688128 (or over the list <A>orders</A>) and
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
#!   The same as <Ref Func="PerfectId_DatabaseTest_small"/>, for the four
#!   orders 245760, 344064, 491520 and 688128, which have many perfect
#!   groups (or for the list <A>orders</A>); in addition, the average,
#!   median and maximal runtime is printed for every order.  On an Apple
#!   M4, the test takes about 15 minutes.
DeclareGlobalFunction("PerfectId_DatabaseTest_large");

#!   The folder <F>tst</F> of the package contains further benchmarking
#!   functions that are useful for debugging and runtime comparisons; see
#!   the file <F>tst/benchmarks.g</F>.
