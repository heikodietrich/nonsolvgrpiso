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
#!   The package provides a fast function <C>PerfectId(P)</C> to identify an
#!   arbitrary perfect group <M>P</M> with a library group <C>PerfectGroup(n,k)</C> (see
#!   <Cite Key="HP89"/> and <Cite Key="Hul22"/>). For covered orders,
#!   <Ref Func="PerfectId"/> returns <C>[n,k]</C> exactly when the input group
#!   <M>P</M> is isomorphic to <C>PerfectGroup(n,k)</C>. It evaluates an adaptive chain
#!   of invariants instead of constructing an explicit isomorphism.
#!   <Ref Func="PerfectIdRange"/> lists the covered orders: currently all
#!   orders below 2000000 are covered, except for the ten orders 245760,
#!   344064, 491520, 688128, 737280, 983040, 1290240, 1376256, 1843200 and
#!   1966080 (443 orders and 2265 groups). New orders
#!   will be added in the future.
#!   <P/>
#!   To obtain stable statistics, here are median timings on the whole perfect
#!   group catalogue (on a laptop with a 2 GHz CPU, 2 GB of RAM) :
#!   <Table Align="|l|r|r|r|r|r|r|r|">
#!   <HorLine/>
#!   <Row><Item>Perfect groups of order:</Item><Item>43008</Item><Item>61440</Item>
#!   <Item>86016</Item><Item>122880</Item><Item>172032</Item>
#!   <Item>230400</Item><Item>Other groups</Item></Row>
#!   <HorLine/>
#!   <Row><Item>Median identification time</Item><Item>67 ms</Item>
#!   <Item>88 ms</Item><Item>122 ms</Item><Item>239 ms</Item>
#!   <Item>250 ms</Item><Item>86 ms</Item><Item>47 ms</Item></Row>
#!   <HorLine/>
#!   </Table>
#!   Each median uses one randomly conjugated copy of every catalogue group
#!   to remove pre-knowledge of the group structure; the other-groups column
#!   pools the remaining 172 orders. The benchmarking functions in the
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
#!   For groups with <M>|P|&lt;245760</M>, <C>PerfectId</C> usually identifies
#!   the group in less than a second; groups of larger order (in future
#!   additions to this package) might take longer.
#!   Here are typical speed-up factors (GAP runtime divided by
#!   <C>PerfectId</C> runtime) compared with GAP's original method for
#!   <C>PerfectIdentification</C>, from the medians over several library runs.
#!   <Table Align="|l|r|r|r|r|r|r|r|">
#!   <HorLine/>
#!   <Row><Item>Order</Item><Item>15360</Item><Item>30720</Item>
#!   <Item>43008</Item><Item>61440</Item><Item>86016</Item>
#!   <Item>122880</Item><Item>172032</Item></Row>
#!   <HorLine/>
#!   <Row><Item>Typical speed-up factor</Item><Item>56</Item>
#!   <Item>195</Item><Item>145</Item><Item>293</Item>
#!   <Item>187</Item><Item>128</Item><Item>90</Item></Row>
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
#!     If <M>N=1</M> (this holds for 238 of the 443 orders), the answer is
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
#!   tree, for the order 122880 with 258 groups, has depth five.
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
#!   &GAP; must already know that <A>P</A> is perfect, that is,
#!   <C>HasIsPerfectGroup(P)</C> must be <K>true</K>; call
#!   <C>IsPerfectGroup(P)</C> first if necessary.  If <A>P</A> is not perfect,
#!   then <K>fail</K> is returned.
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
#!   </Item>
#!   <Mark><C>return_record := true</C></Mark>
#!   <Item>
#!     Return a record with the components <C>status</C>
#!     (<C>"unique"</C>, <C>"stored"</C>, <C>"not_perfect"</C>,
#!     <C>"order_not_covered"</C> or <C>"no_match"</C>), <C>order</C>,
#!     <C>identifier</C> (the result described above), <C>stages</C> (the
#!     list of pairs <C>[name, runtime]</C> of the invariants that were
#!     evaluated, with their runtimes in milliseconds) and
#!     <C>runtime_ms</C>.  These runtimes are wall-clock times, so that they
#!     include the time of the external <C>pq</C> program of <Package>ANUPQ</Package>.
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
#! gap> IsPerfectGroup(H);;
#! gap> PerfectId(H);
#! [ 58320, 2 ]
#! gap> S := SymmetricGroup(5);;
#! gap> IsPerfectGroup(S);
#! false
#! gap> PerfectId(S);
#! fail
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
#! 193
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
#!   evaluated and how long they took.  For this group, a profile of the
#!   abelian normal subgroups and the class profiles of the central quotients
#!   leave two candidates, <C>PerfectGroup(172032,56)</C> and
#!   <C>PerfectGroup(172032,59)</C>, which are then distinguished by the
#!   standard presentations of their Sylow <M>2</M>-subgroups, computed with
#!   <Package>ANUPQ</Package> (without <Package>ANUPQ</Package>, the indices
#!   of the subgroups returned by <C>LowLayerSubgroups(P,3)</C> are used,
#!   which takes about three seconds).
#! @BeginLogSession
#! gap> G := Group(GeneratorsOfGroup(PerfectGroup(172032, 56)));;
#! gap> r := PerfectId(G, rec(IsPerfect := true, return_record := true));;
#! gap> r.identifier; r.status; r.runtime_ms;
#! [ 172032, 56 ]
#! "unique"
#! 1281
#! gap> r.stages;
#! [ [ "normal_abelian_subgroup_profile", 725 ],
#!   [ "central_quotient_class_profiles", 261 ],
#!   [ "sylow2_standard_code", 294 ] ]
#! @EndLogSession

#! @Arguments
#! @Returns a sorted list of integers
#! @Description
#!   Returns the list of orders <M>n</M> for which <Ref Func="PerfectId"/>
#!   identifies every perfect group of order <M>n</M>.  At the moment, these
#!   are all orders <M>n &lt; 2000000</M> for which the library of perfect
#!   groups contains a group of order <M>n</M>, except for the ten orders
#!   245760, 344064, 491520, 688128, 737280, 983040, 1290240, 1376256,
#!   1843200 and 1966080.
DeclareGlobalFunction("PerfectIdRange");

#! @BeginExampleSession
#! gap> orders := PerfectIdRange();;
#! gap> Length(orders);
#! 443
#! gap> orders{[1..10]};
#! [ 1, 60, 120, 168, 336, 360, 504, 660, 720, 960 ]
#! gap> Sum(orders, NrPerfectGroups);
#! 2265
#! gap> Maximum(List(orders, NrPerfectGroups));
#! 258
#! gap> Filtered(orders, n -> NrPerfectGroups(n) >= 50);
#! [ 61440, 86016, 122880, 172032 ]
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

#! @Arguments [orders]
#! @Returns <K>true</K> if all identifications are correct, <K>false</K>
#!   otherwise
#! @Description
#!   Runs over all orders <M>n</M> in <Ref Func="PerfectIdRange"/> (or over
#!   the list <A>orders</A>) and over all <M>k</M>, and identifies a random
#!   conjugate of each library group <C>PerfectGroup(n,k)</C>.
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
#!   groups with their (wall-clock) runtimes.  On a desktop computer, the
#!   full test takes about 4 minutes.
DeclareGlobalFunction("PerfectId_DatabaseTest");

#!   For example, for the orders 960, 7680 and 15360:
#! @BeginLogSession
#! gap> PerfectId_DatabaseTest([960, 7680, 15360]);
#! order 960 with 2 groups
#! order 7680 with 5 groups
#! order 15360 with 7 groups
#!
#! 14 groups, 0 wrong identifications
#! average time per group: 44 ms
#! average time per group, orders with more than one group: 44 ms
#! the 14 slowest groups:
#!   1.  [ 15360, 6 ]        70 ms
#!   2.  [ 15360, 7 ]        68 ms
#!   3.  [ 15360, 3 ]        60 ms
#!   4.  [ 15360, 5 ]        59 ms
#!   5.  [ 7680, 3 ]         54 ms
#!   6.  [ 15360, 4 ]        51 ms
#!   7.  [ 7680, 1 ]         49 ms
#!   8.  [ 7680, 2 ]         47 ms
#!   9.  [ 7680, 4 ]         46 ms
#!  10.  [ 7680, 5 ]         38 ms
#!  11.  [ 960, 1 ]          32 ms
#!  12.  [ 960, 2 ]          27 ms
#!  13.  [ 15360, 1 ]         6 ms
#!  14.  [ 15360, 2 ]         6 ms
#! true
#! @EndLogSession
#!   The folder <F>tst</F> of the package contains further benchmarking
#!   functions that are useful for debugging and runtime comparisons; see
#!   the file <F>tst/benchmarks.g</F>.
