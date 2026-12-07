#############################################################################
##
##  build.gi                                           nonsolvgrpiso package
##
##  Tools for maintaining the catalogue: building and writing decision trees.
##  These are not needed for identification.  To test a new tree for order
##  n, use PerfectId_DatabaseTest_small([n]).
##
#############################################################################

##  nsgi_BuildSubtree( <n>, <ids>, <stages> )
##
##  Build a decision tree for the groups PerfectGroup(n,k) with k in <ids>,
##  using the invariants named in the list <stages>.  At each node the first
##  stage (in the given order) that splits the remaining candidates is used.
##  Raises an error if the stages do not separate these groups, or if a
##  value is fail (see the component fallback in trees.gi).
BindGlobal("nsgi_BuildSubtree", function(n, ids, stages)
  local groups, cache, value, build;

  groups := [];
  cache := [];
  value := function(k, stage)
    if not IsBound(groups[k]) then
      groups[k] := Group(GeneratorsOfGroup(PerfectGroup(n, k)));
      cache[k] := rec();
    fi;
    if not IsBound(cache[k].(stage)) then
      cache[k].(stage) := nsgi_Invariant(groups[k], stage);
    fi;
    return cache[k].(stage);
  end;

  build := function(ids, first)
    local i, vals, distinct;
    if Length(ids) = 1 then
      return ids[1];
    fi;
    for i in [first .. Length(stages)] do
      vals := List(ids, k -> value(k, stages[i]));
      if fail in vals then
        Error("nsgi_BuildSubtree: ", stages[i], " returns fail");
      fi;
      distinct := DuplicateFreeList(vals);
      if Length(distinct) > 1 then
        return rec(stage := stages[i], values := distinct,
                   children := List(distinct, v ->
                     build(ids{Positions(vals, v)}, i + 1)));
      fi;
    od;
    Error("nsgi_BuildTree: the stages do not separate the groups ", ids,
          " of order ", n);
  end;

  return build(ids, 1);
end);

##  nsgi_BuildTree( <n>, <stages> )
##
##  Build a decision tree for all perfect groups of order <n>, see
##  nsgi_BuildSubtree.  Returns a record as described in trees.gi.
BindGlobal("nsgi_BuildTree", function(n, stages)
  return rec(order := n, groups := NrPerfectGroups(n),
             tree := nsgi_BuildSubtree(n, [1 .. NrPerfectGroups(n)], stages));
end);

##  nsgi_ReplaceSubtree( <n>, <ids>, <stages>[, <keep>] )
##
##  Replace the node of the tree for order <n> whose leaves are exactly the
##  numbers in <ids> by nsgi_BuildSubtree(n, ids, stages).  If <keep> is
##  true, the old node becomes the fallback of the new one; this is needed
##  for sylow2_standard_code, which returns fail if ANUPQ is not available.
##  Only the tree in the current session is changed; save it with
##  nsgi_WriteTrees(nsgi_Trees()).
BindGlobal("nsgi_ReplaceSubtree", function(arg)
  local n, ids, stages, leaves, t, parent, node, pos, new;
  n := arg[1];
  ids := Set(arg[2]);
  stages := arg[3];
  leaves := function(node)
    if IsInt(node) then
      return [node];
    fi;
    return Concatenation(List(node.children, leaves));
  end;
  t := nsgi_Tree(n);
  parent := t;
  node := t.tree;
  pos := 0;
  while not IsInt(node) and Set(leaves(node)) <> ids do
    parent := node;
    pos := PositionProperty(node.children, c -> IsSubset(leaves(c), ids));
    if pos = fail then
      break;
    fi;
    node := node.children[pos];
  od;
  if pos = fail or IsInt(node) then
    Error("nsgi_ReplaceSubtree: no node with the leaves ", ids);
  fi;
  new := nsgi_BuildSubtree(n, ids, stages);
  if Length(arg) > 3 and arg[4] = true then
    new.fallback := node;
  fi;
  if pos = 0 then
    t.tree := new;
  else
    parent.children[pos] := new;
  fi;
  return new;
end);

##  nsgi_WriteTrees( <trees> )
##
##  Write the list <trees> of tree records, sorted by order, to the file
##  gap/perfectid/trees_data.g of the package, and use it in the current
##  session.
BindGlobal("nsgi_WriteTrees", function(trees)
  local file, t;
  trees := SortedList(trees, function(a, b) return a.order < b.order; end);
  file := nsgi_TreeFile();
  PrintTo(file,
    "# PerfectId decision trees, one for every order n in PerfectIdRange()\n",
    "# with more than one perfect group.\n",
    "# See gap/perfectid/trees.gi for the format.\n",
    "return [\n");
  for t in trees do
    AppendTo(file, "\n# order ", t.order, "\n", t, ",\n");
  od;
  AppendTo(file, "\n];\n");
  nsgi_Cache.trees := trees;
  nsgi_Cache.orders := fail;
end);

##  nsgi_WriteTree( <tree> )
##
##  Add the tree record <tree> to gap/perfectid/trees_data.g, replacing any
##  tree for the same order.
BindGlobal("nsgi_WriteTree", function(tree)
  nsgi_WriteTrees(Concatenation(
    Filtered(nsgi_Trees(), t -> t.order <> tree.order), [tree]));
end);

##  nsgi_TreeStages( <node> )
##
##  The list of invariant names used in the tree <node>, with multiplicities.
BindGlobal("nsgi_TreeStages", function(node)
  local stages;
  stages := function(node)
    if IsInt(node) then
      return [];
    fi;
    if IsBound(node.fallback) then
      return Concatenation([node.stage],
        Concatenation(List(node.children, stages)), stages(node.fallback));
    fi;
    return Concatenation([node.stage],
                         Concatenation(List(node.children, stages)));
  end;
  return stages(node);
end);
