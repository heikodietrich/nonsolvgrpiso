# NonsolvGrpIso

*Identification and isomorphisms for non-solvable groups*

By Claude Archer and Heiko Dietrich, based on [AD].

The final code has been improved, streamlined, and tested with Claude Pro.

This GAP package provides functions for constructive and non-constructive
isomorphism testing of finite non-solvable groups. Groups whose perfect
residuum lies in the class 𝒫 defined below are treated differently from
other non-solvable groups, because this class of groups allows us to use
particularly effective algorithms. Currently, the functionality of the
package includes:

1. **Identification of perfect groups:** `PerfectId` is a non-constructive
   identification test for perfect groups; it identifies every perfect group
   of order less than 2000000 with a group in GAP's library
   of perfect groups [HP89, Hul22] (part of GAP 4.16 and earlier, and of the
   PerfGrp package [PerfGrp] for later versions of GAP). Except for the
   seven orders 245760, 344064, 491520, 688128, 983040, 1376256 and 1966080,
   which have many perfect groups, the average identification time is 45 ms
   (49 ms for the orders with more than one perfect group; Apple M4, GAP
   4.16.1). For the first six of these orders the average is between 0.15
   and 0.54 s, and for 1966080 it is 1.7 s, not counting 16 groups for which
   `IsomorphismGroups` is used (see (1) below).
2. **Non-constructive isomorphism testing for perfect residua in 𝒫:**
   `IsIsomorphicNonsolvableGroups_inP` decides whether two non-solvable groups
   whose perfect residua lie in 𝒫 are isomorphic. This requires that the
   perfect residua can be identified, either as PSL(2,p) or SL(2,p), or by (1).
3. **Constructive isomorphism testing for perfect residua in 𝒫:**
   `IsomorphismNonsolvableGroups_inP` constructs an isomorphism between two
   non-solvable groups whose perfect residua lie in 𝒫, if the groups are
   isomorphic.
4. **Hybrid groups:** a hybrid group represents a finite non-solvable group
   by a perfect permutation group, a solvable pc group, and the data that
   connects them. `HybridGroup` constructs a hybrid group from such data,
   and `IsomorphismHybridGroup` converts a non-solvable permutation group
   into a hybrid group. There is no restriction on the perfect residuum.

Future versions will deal with groups whose perfect residuum lies outside 𝒫.
The algorithms are described in [AD].

## Main functions

| function | returns |
|---|---|
| **`IsIsomorphicNonsolvableGroups_inP(G1, G2)`** | `true` or `false` if the non-solvable groups `G1` and `G2` are isomorphic or not, without constructing an isomorphism; `fail` (unsupported) if the perfect residua have the same order and one of them cannot be identified, or if they are isomorphic but do not lie in the class 𝒫 or have one of the orders 245760, 344064, 491520, 688128, 983040, 1376256 and 1966080 |
| **`IsomorphismNonsolvableGroups_inP(G1, G2)`** | an isomorphism `G1 -> G2`, or `false` if the groups are not isomorphic; `fail` (unsupported) if the perfect residua are isomorphic but do not lie in 𝒫. Fast if the perfect residua are PSL(2,p) or SL(2,p), slower otherwise |
| **`PerfectId(P)`** | `[n,k]` such that the perfect group `P` is isomorphic to `PerfectGroup(n,k)`, for all orders `n < 2000000`, or `fail` |
| **`HybridGroup(P, S, U, f, alpha)`** | the hybrid group defined by the perfect permutation group `P`, the solvable group `S`, its normal subgroup `U`, an injective homomorphism `f: U -> P`, and the action `alpha` of `S` on `P` |
| **`IsomorphismHybridGroup(G[, opt])`** | an isomorphism from the non-solvable permutation group `G` to a hybrid group; the record `opt` selects how the solvable supplement is chosen |

Both isomorphism tests return `false` if the groups have different orders,
or if their perfect residua have different orders or are identified as
non-isomorphic, also if the perfect residua do not lie in 𝒫. They raise an
error if one of the groups is solvable.

```gap
gap> LoadPackage("nonsolvgrpiso");;
gap> grp := v -> Group( (4,5)^v[1] * (8,9,10,11),
>        (4,5)^v[2] * (12,13,14,15), (4,5)^v[3] * (16,17,18,19),
>        (4,5)^v[4] * (6,7), (8,10)(9,11), (12,14)(13,15),
>        (16,18)(17,19), (1,2,3,4,5), (3,4,5) );;
gap> G1 := grp( [0,0,1,0] );; G2 := grp( [0,0,1,1] );;
gap> G3 := grp( [0,1,0,0] );;
gap> IsIsomorphicNonsolvableGroups_inP( G1, G2 );
false
gap> IsIsomorphicNonsolvableGroups_inP( G1, G3 );
true
gap> iso := IsomorphismNonsolvableGroups_inP( G1, G3 );;
gap> G := Group(GeneratorsOfGroup(PerfectGroup(122880, 100)));;
gap> IsPerfectGroup(G);;
gap> PerfectId(G);
[ 122880, 100 ]
```

The groups `G1`, `G2`, `G3` have order 7680 and perfect residuum A5; both
isomorphism tests take a few milliseconds, whereas `IsomorphismGroups(G1, G3)`,
which also constructs an isomorphism, takes about 20 seconds (Apple M4,
GAP 4.16.1).

Further public functions: `PerfectIdRange()` (the orders covered by
`PerfectId`), `PerfectId_DatabaseTest_small()` and
`PerfectId_DatabaseTest_large()` (see *Tests*). The package also
installs a method for GAP's attribute `PerfectIdentification`, which uses
`PerfectId` for the covered orders. For hybrid groups (see (4)), the further
public functions are `HybridGroupNC(P, S, U, f, alpha)` (like `HybridGroup`,
without checking the input), `HybridGroupEmbedding(H, nr)` (the embeddings
of `P` and `S` into the hybrid group `H`), the attribute
`HybridGroupSupplementInfo(H)` (how `IsomorphismHybridGroup` chose the
supplement), and the filters `IsHybridGroup` and `IsHybridGroupElement`.
All other functions and variables are internal; except for further filters
such as `IsHybridGroupElementRep`, their names start with `nsgi_`.

## Requirements

The package requires GAP 4.16.1 or later and the following packages:

* **autpgrp**: automorphism groups of p-groups, for supplement flags that
  are p-groups and for some invariants of Sylow 2-subgroups used by
  `PerfectId`;
* **ANUPQ** [ANUPQ]: some nodes of the decision trees of `PerfectId` use the
  standard presentations of Sylow 2-subgroups computed by ANUPQ;
* **CRISP**: methods for the normal and characteristic subgroups of
  solvable groups; some invariants used by `PerfectId` compute the
  characteristic subgroups of a Sylow 2-subgroup;
* **recog**: constructive recognition of PSL(2,p) and SL(2,p), used by
  `IsomorphismNonsolvableGroups_inP` [recog];
* **tomlib**: tables of marks, used by GAP's computation of maximal subgroups
  for some invariants of `PerfectId`.

For reasons of size, the library of perfect groups of GAP 4.16 and of the
PerfGrp package does not contain the groups of the orders 1376256 and 1966080
by default; they are in the files `perf27.grp` and `perf33.grp` available
from <https://github.com/hulpke/extraperfect>. `PerfectId` does not need
these files, except for 61 of the 7344 groups of order 1966080, which it
identifies by comparison with groups of the library (see
[How PerfectId works](#how-perfectid-works)); for these, GAP asks for the
file `perf33.grp`. Install it in the `grp` directory of GAP 4.16, or in the
`data` directory of the PerfGrp package for later versions of GAP.

The identification and the isomorphism tests carry out all computations in
permutation groups: groups in other representations (for example matrix
groups or finitely presented groups) are first converted with
`IsomorphismPermGroup`. For large matrix groups, this
conversion can take considerably longer than the actual identification or
isomorphism test.

## Installation

The source code is on GitHub at
<https://github.com/heikodietrich/nonsolvgrpiso>; please report problems
in its [issue tracker](https://github.com/heikodietrich/nonsolvgrpiso/issues).
The package homepage <https://heikodietrich.github.io/nonsolvgrpiso/> has
the current release archive and the
[manual](https://heikodietrich.github.io/nonsolvgrpiso/doc/chap0_mj.html);
all releases are listed at
<https://github.com/heikodietrich/nonsolvgrpiso/releases>.

To install the package, unpack the release archive in the `pkg` folder of
your GAP installation (or in another folder for GAP packages) and load it
with `LoadPackage("nonsolvgrpiso");`. The package contains no code that
needs to be compiled. The manual is included in the release archive; in a
clone of the git repository it is built with `gap makedoc.g` (this requires
the package AutoDoc).

## The class 𝒫

An *outer involution* of a group P is an involution in Aut(P) \ Inn(P).
The class 𝒫 consists of the perfect groups P ≠ 1 with |Z(P)| ≤ 2 and
Aut(P) = ⟨Inn(P), t⟩ for an outer involution t or t = 1, such that all outer
involutions of P are conjugate under Inn(P); see [AD].

For every prime p > 3, PSL(2,p) and SL(2,p) lie in 𝒫. By a theorem of
Herzog [Her69], they are the only perfect groups of their orders
p(p²−1)/2 and p(p²−1), so they are identified by their order, for every prime
p > 3. Moreover, they can be identified constructively, that is, an
isomorphism to PSL(2,p) or SL(2,p) can be constructed, with the recog
package [recog]. For the perfect groups of order 1 < n in `PerfectIdRange()`,
except for the orders 245760, 344064, 491520, 688128, 983040, 1376256 and 1966080, the package stores |Z(P)|, |Out(P)| and the number of Aut(P)-classes of outer
involutions (`gap/isom_in_P/perfect_db.gi`): 129 of these 2519 groups lie
in 𝒫, and 63 of these are PSL(2,p) or SL(2,p).
More than 97% of the non-solvable groups of order 60·2^k for k = 4, ..., 9
have perfect residuum A5 = PSL(2,5) or SL(2,5), and more than 99.9% of the
non-solvable groups of order less than 23040 have a perfect residuum in 𝒫
[AD].

## (1) Identification of perfect groups

`PerfectId(P)` returns `[n,k]` such that the perfect group `P` is isomorphic
to `PerfectGroup(n,k)`, using isomorphism invariants; only for 61 of the 7344
groups of order 1966080 does it use an isomorphism test as a last step, which
for 16 of them can be slow (see below). It currently
identifies every perfect group of order less than 2000000, that is,
all 15768 groups of the 453 orders returned by `PerfectIdRange()`; for groups
of other orders it returns `fail`. Extending the functionality to further
orders is work in progress.

* If it is not yet known whether `P` is perfect, this is tested first with
  `IsPerfectGroup(P)`; if `P` is not perfect, `PerfectId(P)` returns `fail`.
  The option `rec(IsPerfect := true)` skips this test (the caller guarantees
  that `P` is perfect), and `rec(return_record := true)` returns a record
  with a status (`"identified"`, `"stored"`, `"not_perfect"`,
  `"order_not_covered"` or `"no_match"`), the invariants used and their
  runtimes (wall-clock time in ms).
* A successful identification is stored in the attribute
  `PerfectIdentification(P)`; if this attribute is already known,
  `PerfectId(P)` returns it immediately.
* The package installs a method for `PerfectIdentification`, so
  `PerfectIdentification(P)` uses `PerfectId` for the covered orders and
  GAP's own methods otherwise.
* `PerfectId_DatabaseTest_small()` identifies a random conjugate of every
  group `PerfectGroup(n,k)` with `n` in `PerfectIdRange()`, except for the
  orders 245760, 344064, 491520, 688128, 983040, 1376256 and 1966080, and prints the
  average runtime per group and the 30 slowest groups.
  `PerfectId_DatabaseTest_large()` does the same for these orders except
  1966080, which have many perfect groups (582, 291, 1004, 508, 1880 and
  1639) and have separate decision trees; the order 1966080 (7344 groups) is
  tested with `PerfectId_DatabaseTest_large([1966080])`.

### How PerfectId works

Let `G` be a perfect group of order `n` covered by the catalogue.

1. **Single group.** If the library contains only one perfect group of order
   `n` (238 of the 453 orders), the answer is `[n,1]`.

2. **Representation.** If `G` is not a permutation group, it is first
   converted with `IsomorphismPermGroup`. Permutation groups of degree more
   than 10000 (for example regular representations) are first reduced with
   `SmallerDegreePermutationRepresentation`.

3. **Decision tree.** If there are several groups, the package has a decision
   tree for order `n`. It was computed in advance from the groups
   `PerfectGroup(n,1)`, ..., `PerfectGroup(n,N)`. Each inner node names an
   isomorphism invariant and stores the values of that invariant on the
   library groups below the node. These values are pairwise different, and
   there is one child per value. Each leaf is a catalogue number `k`.

4. **Walking the tree.** Starting at the root, `PerfectId` evaluates the
   node's invariant on `G`, looks up the result among the stored values and
   moves to the corresponding child. When it reaches a leaf `k`, it returns
   `[n,k]`.

**Why this is correct.** The library is complete for order `n`, so `G` is
isomorphic to exactly one `PerfectGroup(n,k)`. Every invariant has the same
value on isomorphic groups. So at each node the value of `G` equals the value
stored for `PerfectGroup(n,k)`, and the walk follows the path of that group
to its leaf. No isomorphism test is needed, except for 61 groups of order
1966080, where the last node decides between 2 to 4 candidates by an
isomorphism test and accepts only a checked isomorphism. For the following
45 groups `PerfectGroup(1966080,k)` it tests isomorphism of Sylow
2-subgroups (a few seconds); the candidates are the groups with k in
{54, 58}, {63, 73}, {71, 72}, {148, 155}, {151, 161}, {153, 160},
{176, 179}, {197, 200, 205}, {241, 242}, {283, 284}, {518, 519},
{523, 525, 531, 532}, {524, 527}, {526, 528, 529, 534}, {530, 533},
{536, 537}, {542, 545}, {543, 544}, {1673, 1674}, {1681, 1682}.
For the following 16 groups it uses `IsomorphismGroups` (which can be slow;
it prints a warning); the candidates are the groups with k in
{2727, 2728}, {2730, 2732}, {2805, 2806}, {2866, 2867}, {2882, 2883},
{2920, 2921}, {5644, 5647}, {5713, 5716}.
The groups with k in {1539, 1541} and {1660, 1662} are separated by the
invariant `large_sylow2_quotient_aut_orders` (about 2.5 s in total, see below).
If a value is ever not found,
the walk continues in the `fallback` subtree of the node if there is one
(see below); otherwise `PerfectId` reports `no_match` and returns `fail`. This
cannot happen for a correct input; the full values are stored rather than
hashes, so such a mismatch is always detected.

**The invariants** (`gap/perfectid/invariants.gi`) are cheap structural
data. In the trees for all orders except the seven large orders 245760,
344064, 491520, 688128, 983040, 1376256 and 1966080, the most frequently
used, by number of tree nodes (including the nodes of the fallback subtrees,
see below), are:

| invariant | nodes | what it is |
|---|---|---|
| `sylow2_class_centralizer_profile` | 160 | for the classes of a Sylow 2-subgroup S: element order, class size, abelian invariants of the centraliser in S |
| `centre` | 98 | order and `IdGroup` of Z(G) |
| `class_profile` | 74 | sorted pairs (element order, class size) over all conjugacy classes |
| `sylow_odd_profile` | 66 | for every odd prime p with p² dividing \|G\|: abelian invariants and the pairs (element order, class size) of a Sylow p-subgroup |
| `sylow2_maximal_abelian_profile` | 66 | the abelian invariants of the maximal subgroups of S |
| `sylow2_series_profile` | 62 | orders and abelian invariants along the derived, lower central and upper central series of S |
| `sylow2_frattini_profile` | 54 | orders and abelian invariants along the Frattini series of S |
| `normal_subgroup_order_profile` | 39 | the orders of all normal subgroups |
| `aut_sylow2` | 37 | the order of Aut(S) for a Sylow 2-subgroup S |
| `involution_class_sizes` | 26 | the class sizes of the involutions, computed from the classes of a Sylow 2-subgroup |

Thirty-six further invariants (46 in total) are used at most 24 times each.
Most of these trees are very shallow: 93 trees have depth 1, 71 have depth 2,
and the deepest trees (orders 122880 and 1843200) have depth 5.

**The seven large orders.** Their trees (in the files
`gap/perfectid/trees_*_data.g*`, with their invariants in
`gap/perfectid/perfectid_large.gi`) are larger (131 to 3474 nodes, depth 5 to 9)
and use more than 90 invariants. Besides invariants of a Sylow 2-subgroup S, of
maximal subgroups and of conjugacy classes, some of them recurse: they
identify smaller sections with `PerfectId` itself, for example the quotients
G/N by the minimal normal subgroups N or by central subgroups, and the
perfect residua of the maximal subgroups. Another one, the *t-invariant*
(`large_sylow2_t_orbit_subgroups`, used for order 1966080 when N_G(S) has
a Sylow 3-subgroup ⟨t⟩ of order 3), is the multiset of [|H|, |N_L(H)|],
where L = N_G(S) and H runs over the subgroups ⟨a, a^t⟩ of S with a of
order 4 and a·a^t·a^(t²) = 1. The invariant
`large_sylow2_quotient_aut_orders` separates the groups 1539 and 1541, and
1660 and 1662, of order 1966080: with S as a pc group,
M = Z(S) ∩ γ₄(S) and Q = S/M (of order 2^15), it is the multiset of the
orders |Aut(Q/N)| (computed with autpgrp), where N runs over the subgroups
of order 2 of γ₃(Q). The Sylow 2-subgroups of these groups agree in all
other invariants that were tried (sections, class and centraliser data,
|Aut(S)|), and the isomorphism tests of the Sylow 2-subgroups are too
slow.

**ANUPQ.** Seven nodes (the packets {1,2} of order 7200, {58,59} of order
61440, {79,80}, {86,87}, {138,139} of order 122880, and {56,59},
{64,76,90,91} of order 172032) use `sylow2_standard_code`: the code of the
standard presentation of a Sylow 2-subgroup, computed by ANUPQ's
`EpimorphismStandardPresentation`. If ANUPQ is not loaded or its `pq`
program fails, the invariant returns `fail`, and the walk continues in the
`fallback` subtree of the node, which holds the invariants used before. The
node that separates the groups 3 and 4 of order 122880 also keeps its
previous invariant as such a fallback. The trees of the large orders 344064,
688128, 983040, 1376256 and 1966080 also use `sylow2_standard_code`; most
of these nodes have no fallback, so if the `pq` program fails there,
`PerfectId` repeats the walk once on a new copy of the group and otherwise
returns `fail`.

The trees are cost-sensitive: at every node the invariant was chosen to keep
the expected runtime low, so expensive invariants are only evaluated on the
small sets of groups that the cheap ones cannot separate.

## (2) Non-constructive isomorphism testing for perfect residua in 𝒫

`IsIsomorphicNonsolvableGroups_inP(G1, G2)` returns `true` or `false` if the
non-solvable groups `G1` and `G2` are isomorphic or not, without
constructing an isomorphism between them or between their perfect residua.
It returns `fail` (unsupported) if the perfect residua have the same order
and one of them cannot be identified (it is neither PSL(2,p) nor SL(2,p),
and its order is not in `PerfectIdRange()`), or if they are isomorphic but
do not lie in 𝒫 or have one of the orders 245760, 344064, 491520, 688128, 983040, 1376256 and 1966080 (for
these orders, the package does not store which groups lie in 𝒫). The supplement flags are compared by constructing an
isomorphism between the solvable supplements with GAP's `IsomorphismGroups`
and then deciding whether C_G(P) and Z(P) can be mapped onto each other by
an automorphism of the supplement (computed with autpgrp for p-groups). The
groups can be given in any representation for which GAP can compute
`IsomorphismPermGroup`. This is the non-constructive isomorphism test of
[AD]; see the example under *Main functions*.

## (3) Constructive isomorphism testing for perfect residua in 𝒫

`IsomorphismNonsolvableGroups_inP(G1, G2)` returns an isomorphism
`G1 -> G2` if the non-solvable groups `G1` and `G2` are isomorphic, and
`false` otherwise; it returns `fail` (unsupported) if the perfect residua are
isomorphic but do not lie in 𝒫. The returned isomorphism is known to be
bijective. This is the constructive isomorphism test of [AD]. It is fast
if the perfect residua are PSL(2,p) or SL(2,p), and can be slow otherwise.
If the perfect residua have the same order and one of them cannot be
identified, or if they are isomorphic and have one of the orders 245760, 344064, 491520, 688128, 983040, 1376256 and 1966080,
the function prints `warning: fallback branch, likely to be
slow` and continues with a slower method. For example, the result can be
checked as follows:

```gap
gap> iso := IsomorphismNonsolvableGroups_inP( G1, G3 );;
gap> gens := GeneratorsOfGroup( G1 );;
gap> hom := GroupHomomorphismByImages( G1, G3, gens,
>              List( gens, g -> Image( iso, g ) ) );;
gap> hom <> fail and IsBijective( hom );
true
gap> M := DirectProduct( MathieuGroup( 23 ), CyclicGroup( IsPermGroup, 2 ) );;
gap> IsIsomorphicNonsolvableGroups_inP( M, M^(1,2) );   # |M23| not covered
fail
gap> iso := IsomorphismNonsolvableGroups_inP( M, M^(1,2) );;
warning: fallback branch, likely to be slow
```

## (4) Hybrid groups

A hybrid group describes a non-solvable group G with perfect residuum P by a
permutation group isomorphic to P, a pc group isomorphic to a solvable
supplement S to P in G, and the data that connects them; see Chapter 5 of the
manual. `HybridGroup(P, S, U, f, alpha)` constructs a hybrid group from such
data, and `IsomorphismHybridGroup(G)` converts a non-solvable permutation
group `G` into a hybrid group; its optional record chooses the supplement (the
methods `"inP"` and `"sylow"`, or a given supplement). For example, if P = A5
and the generator of the cyclic group S of order 2 acts on P as the
transposition (4,5), then the hybrid group is isomorphic to S5:

```gap
gap> P := AlternatingGroup( 5 );;
gap> S := CyclicGroup( IsPcGroup, 2 );;
gap> U := TrivialSubgroup( S );;
gap> f := GroupHomomorphismByImages( U, P, [], [] );;
gap> H := HybridGroup( P, S, U, f, [ (4,5) ] );
<hybrid group of size 120 with 3 generators>
gap> GeneratorsOfGroup( H );
[ (f1, ()), (1, (1,2,3,4,5)), (1, (3,4,5)) ]
gap> G := PGL(2,11);;
gap> iso := IsomorphismHybridGroup( G );;
gap> HybridGroupSupplementInfo( Image( iso ) );
rec( Method := "inP" )
gap> g := G.1 * G.2;;
gap> PreImagesRepresentative( iso, Image( iso, g ) ) = g;
true
```

The elements of a hybrid group are pairs of an element of S and a permutation
in P, so they are short even if the group has no faithful permutation
representation of small degree; the manual gives an example in which every
faithful permutation representation has degree at least 2^30. If a group is
given as a permutation group of small degree, it is usually better to compute
in this permutation group with GAP's algorithms for permutation groups.

## Tests

The folder `tst` contains the test files `isom_in_P.tst` (the isomorphism
tests), `perfectid.tst` (`PerfectId` and `PerfectIdRange`), `hybrid.tst`
(hybrid groups), and `nonsolvgrpiso0*.tst` (the examples of the manual,
extracted by `makedoc.g`).
A single test file is run with GAP's function `Test`, which prints the name
of the test file and its runtime in milliseconds, and returns `true` if every
input in the file produces the stored output; otherwise it prints the
differences and returns `false`:

```gap
gap> LoadPackage("nonsolvgrpiso");;
gap> Test(Filename(DirectoriesPackageLibrary("nonsolvgrpiso", "tst"), "isom_in_P.tst"));
isom_in_P.tst
msecs: ...
true
```

All test files are run with `TestDirectory` (about 3 minutes):

```gap
gap> TestDirectory(DirectoriesPackageLibrary("nonsolvgrpiso", "tst"));
```

The file `tst/testall.g` also runs all test files, but it is meant for
automatic testing and quits GAP afterwards; so reading it, or calling
`TestPackage("nonsolvgrpiso")`, ends the GAP session. From a terminal, in the
folder of the package:

```sh
gap -q tst/testall.g
```

`isom_in_P.tst` compares both isomorphism tests on pairs of
isomorphic and non-isomorphic groups (residua PSL(2,p) and SL(2,p), groups
with `G = PC` and `G > PC`, residua outside 𝒫, the fallback branch), and
checks that every map returned by `IsomorphismNonsolvableGroups_inP` is an
isomorphism: the images of the generators must define a homomorphism
(`GroupHomomorphismByImages` does not return `fail`), which must be bijective.

The full test of `PerfectId` identifies a random conjugate of every catalogue
group. It is split into two parts: `PerfectId_DatabaseTest_small()` tests
all orders except 245760, 344064, 491520, 688128, 983040, 1376256 and 1966080 (about 3 minutes), and
`PerfectId_DatabaseTest_large()` tests these orders, which have many perfect
groups, except 1966080 (about half an hour); the order 1966080 is tested with
`PerfectId_DatabaseTest_large([1966080])` (several hours):

```gap
gap> LoadPackage("nonsolvgrpiso");;
gap> PerfectId_DatabaseTest_small();
gap> PerfectId_DatabaseTest_large();
```

`PerfectId_DatabaseTest_small([960, 7680])` tests only the given orders. The file
`tst/benchmarks.g` contains further benchmarking functions for `PerfectId`;
see the comments at the top of the file:

```gap
gap> Read(Filename(DirectoriesPackageLibrary("nonsolvgrpiso", "tst"), "benchmarks.g"));
gap> PerfectId_MedianRuntimeTable(1);  # median runtimes, as in the manual
gap> Compare_PerfectId(15360, 4);     # PerfectId vs. PerfectIdentification
```

## Extending the catalogue of PerfectId

To add an order `n`, choose a list of invariants (names of components of
`nsgi_Invariants`, cheap ones first), build the tree, save it and test it:

```gap
gap> t := nsgi_BuildTree(n, ["centre", "class_profile",
>        "sylow2_class_centralizer_profile", "aut_sylow2", "power_maps"]);;
gap> nsgi_WriteTree(t);
gap> PerfectId_DatabaseTest_small([n]);
```

`nsgi_BuildTree` uses, at each node, the first invariant in the list that
splits the remaining groups. It raises an error if the invariants do not
separate all groups. `nsgi_WriteTree` adds the tree to
`gap/perfectid/trees_data.g`, replacing an older tree for the same order.
The trees of the seven large orders are stored separately, in the files
`gap/perfectid/trees_*_data.g*`, and are built and written with the
functions in `gap/perfectid/perfectid_large.gi`.
New invariants can be added as further components of `nsgi_Invariants`.
Their values must not depend on the representation of the group, for example
because they are sorted or `Collected`.

To change a single node of an existing tree, rebuild it from the library
groups with other invariants and save all trees:

```gap
gap> nsgi_ReplaceSubtree(122880, [153, 157],
>        ["sylow2_characteristic_subgroup_count"]);;
gap> nsgi_ReplaceSubtree(61440, [58, 59], ["sylow2_standard_code"], true);;
gap> nsgi_WriteTrees(nsgi_Trees());
```

The last argument `true` keeps the old node as the `fallback` of the new one;
this is needed for `sylow2_standard_code`, which returns `fail` if ANUPQ is
not available.

New orders in `PerfectIdRange()` also need entries in
`gap/isom_in_P/perfect_db.gi`, so that the isomorphism tests can decide
whether the perfect residua lie in 𝒫: an identified perfect group without
an entry is only supported if it is PSL(2,p) or SL(2,p), and otherwise the
tests return `fail`.

## References

* [AD] C. Archer and H. Dietrich, *Supplement flags and isomorphisms of
  non-solvable groups*, submitted,
  [arXiv:2612.17827](https://arxiv.org/abs/2612.17827).
* [ANUPQ] G. Gamble, W. Nickel, E. O'Brien and M. Horn, *ANUPQ, ANU
  p-Quotient*, Version 3.3.3, 2025, GAP package,
  <https://gap-packages.github.io/anupq/>.
* [GAP] The GAP Group, *GAP -- Groups, Algorithms, and Programming*,
  Version 4.16.1, 2026, <https://www.gap-system.org>.
* [Her69] M. Herzog, *On finite groups with independent cyclic Sylow
  subgroups*, Pacific J. Math. 29 (1969), 285–293,
  [doi:10.2140/pjm.1969.29.285](https://doi.org/10.2140/pjm.1969.29.285).
* [HP89] D. F. Holt and W. Plesken, *Perfect groups*, Oxford Mathematical
  Monographs, The Clarendon Press, Oxford University Press, New York, 1989.
* [Hul22] A. Hulpke, *The perfect groups of order up to two million*,
  Math. Comp. 91 (2022), no. 334, 1007–1017,
  [doi:10.1090/mcom/3684](https://doi.org/10.1090/mcom/3684).
* [PerfGrp] A. Hulpke, *PerfGrp, GAP Library of Finite Perfect Groups*,
  Version 1.0.0, 2026, GAP package, <https://gap-packages.github.io/perfgrp/>.
* [recog] M. Neunhöffer, Á. Seress et al., *recog, A package for constructive
  recognition of permutation and matrix groups*, Version 1.5.1, 2026, GAP
  package, <https://gap-packages.github.io/recog/>.
