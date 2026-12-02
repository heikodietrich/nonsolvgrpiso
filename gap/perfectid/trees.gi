#############################################################################
##
##  trees.gi                                           nonsolvgrpiso package
##
##  Decision trees and the identification algorithm.
##
##  The file gap/perfectid/trees_data.g contains, for every order n with
##  NrPerfectGroups(n) > 1 in the catalogue, a decision tree for the groups
##  PerfectGroup(n,k).  The catalogue consists of all orders n < 2*10^6 (the
##  range of the library of perfect groups) with NrPerfectGroups(n) = 1, and
##  all orders with a tree in this file.
##  The file is a GAP function body "return [ ... ];", read with
##  ReadAsFunction when a tree is needed for the first time.  The list
##  contains one record per order, with the components
##
##    order   n,
##    groups  NrPerfectGroups(n),
##    tree    the root node.
##
##  A node is either an integer k (a leaf: the group is PerfectGroup(n,k)) or
##  a record with the components
##
##    stage     the name of an invariant in nsgi_Invariants,
##    values    the values of this invariant on the catalogue groups below
##              this node (pairwise different),
##    children  the subtrees; children[i] belongs to values[i],
##
##  and optionally
##
##    fallback  a subtree for the same groups, used if the invariant returns
##              fail or a value that is not stored (sylow2_standard_code
##              returns fail if ANUPQ is not available or fails; another
##              version of ANUPQ might return a code that is not stored).
##
##  To identify G, start at the root, evaluate the invariant of the current
##  node on G, and descend to the child whose stored value equals the result.
##  Since all invariants are isomorphism invariants and G is isomorphic to
##  exactly one catalogue group, this ends in the leaf of that group.
##
#############################################################################

##  An upper bound for the orders covered by the catalogue: the library of
##  perfect groups contains all perfect groups of order less than 2*10^6.
BindGlobal("nsgi_MaxOrder", 1999999);

##  Session cache: the trees (fail until gap/perfectid/trees_data.g has been
##  read) and the list of catalogue orders.
BindGlobal("nsgi_Cache", rec(trees := fail, orders := fail));

##  The file containing the trees.
BindGlobal("nsgi_TreeFile", function()
  return Filename(DirectoriesPackageLibrary("nonsolvgrpiso",
                                            "gap/perfectid")[1],
                  "trees_data.g");
end);

##  The list of all tree records, sorted by order (read on first use).
BindGlobal("nsgi_Trees", function()
  if nsgi_Cache.trees = fail then
    nsgi_Cache.trees := ReadAsFunction(nsgi_TreeFile())();
  fi;
  return nsgi_Cache.trees;
end);

##  The tree record for order n, or fail.
BindGlobal("nsgi_Tree", n -> First(nsgi_Trees(), t -> t.order = n));

##  true iff every perfect group of order n can be identified.
BindGlobal("nsgi_IsCatalogueOrder", function(n)
  local nr;
  if not IsPosInt(n) or n > nsgi_MaxOrder then
    return false;
  fi;
  nr := NrPerfectGroups(n);
  return nr = 1 or (nr > 1 and nsgi_Tree(n) <> fail);
end);

##  The wall-clock time in milliseconds.  It is used instead of Runtime()
##  because sylow2_standard_code runs the external pq program.
BindGlobal("nsgi_Clock", function()
  local t;
  t := NanosecondsSinceEpoch();
  if t = fail then
    return Runtime();
  fi;
  return QuoInt(t, 1000000);
end);

##  Walk the tree <node> for the group G.  The invariants evaluated are
##  appended to the list <stages> as pairs [name, runtime in ms].  If the
##  value of an invariant is fail or not stored, the walk continues in the
##  fallback subtree of the node, if there is one.  Returns the catalogue
##  number k, or fail if a value is not found in the tree.
BindGlobal("nsgi_WalkTree", function(G, node, stages)
  local t, value, pos;
  while not IsInt(node) do
    t := nsgi_Clock();
    value := nsgi_Invariant(G, node.stage);
    Add(stages, [node.stage, nsgi_Clock() - t]);
    pos := fail;
    if value <> fail then
      pos := Position(node.values, value);
    fi;
    if pos <> fail then
      node := node.children[pos];
    elif IsBound(node.fallback) then
      node := node.fallback;
    else
      return fail;
    fi;
  od;
  return node;
end);

##  A permutation group isomorphic to G, of moderate degree if possible.
##  The invariants are much faster for permutation groups than for groups in
##  other representations (for example a generic direct product), so other
##  groups are converted first.  For degrees above 10000 (for example
##  regular representations) it pays to reduce the degree first; the library
##  groups have much smaller degrees.
BindGlobal("nsgi_PermGroup", function(G)
  if not IsPermGroup(G) then
    G := Image(IsomorphismPermGroup(G));
  fi;
  if NrMovedPoints(G) > 10000 then
    G := Image(SmallerDegreePermutationRepresentation(G));
  fi;
  return G;
end);

##  Identify the perfect group G.  Returns a record with the components
##  status ("identified", "order_not_covered" or "no_match"), order,
##  identifier ([n,k] or fail), stages and runtime_ms.
BindGlobal("nsgi_Identify", function(G)
  local t, n, stages, k, status;
  t := nsgi_Clock();
  n := Size(G);
  stages := [];
  if not nsgi_IsCatalogueOrder(n) then
    return rec(status := "order_not_covered", order := n, identifier := fail,
               stages := stages, runtime_ms := nsgi_Clock() - t);
  fi;
  if NrPerfectGroups(n) = 1 then
    k := 1;
  else
    k := nsgi_WalkTree(nsgi_PermGroup(G), nsgi_Tree(n).tree, stages);
  fi;
  if k = fail then
    status := "no_match";
  else
    status := "identified";
    k := [n, k];
  fi;
  return rec(status := status, order := n, identifier := k,
             stages := stages, runtime_ms := nsgi_Clock() - t);
end);
