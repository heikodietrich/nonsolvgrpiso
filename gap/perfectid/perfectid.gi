#############################################################################
##
##  perfectid.gi                                       nonsolvgrpiso package
##
##  The public functions and the method for PerfectIdentification.
##
#############################################################################

InstallGlobalFunction(PerfectId, function(arg)
  local G, options, result;
  if not Length(arg) in [1, 2] or not IsGroup(arg[1])
     or (Length(arg) = 2 and not IsRecord(arg[2])) then
    Error("usage: PerfectId(G) or PerfectId(G, options)");
  fi;
  G := arg[1];
  options := rec();
  if Length(arg) = 2 then
    options := arg[2];
  fi;

  if HasPerfectIdentification(G) then
    result := rec(status := "stored", order := Size(G),
                  identifier := PerfectIdentification(G), stages := [],
                  runtime_ms := 0);
  elif IsBound(options.IsPerfect) and options.IsPerfect = true then
    result := nsgi_Identify(G);
  elif not HasIsPerfectGroup(G) then
    Error("PerfectId: GAP does not know whether G is perfect; ",
          "call IsPerfectGroup(G) first");
  elif not IsPerfectGroup(G) then
    result := rec(status := "not_perfect", order := Size(G),
                  identifier := fail, stages := [], runtime_ms := 0);
  else
    result := nsgi_Identify(G);
  fi;

  if result.identifier <> fail and not HasPerfectIdentification(G) then
    SetPerfectIdentification(G, result.identifier);
  fi;
  if IsBound(options.return_record) and options.return_record = true then
    return result;
  fi;
  return result.identifier;
end);

InstallGlobalFunction(PerfectIdRange, function()
  if nsgi_Cache.orders = fail then
    nsgi_Cache.orders := Filtered(SizesPerfectGroups(), nsgi_IsCatalogueOrder);
  fi;
  return ShallowCopy(nsgi_Cache.orders);
end);

InstallGlobalFunction(PerfectId_DatabaseTest, function(arg)
  local orders, times, failures, n, k, P, g, t, id, multi, slowest, i;
  if Length(arg) = 0 then
    orders := PerfectIdRange();
  else
    orders := arg[1];
  fi;
  times := [];      # pairs [runtime in ms, [n,k]]
  failures := [];
  for n in orders do
    Print("order ", n, " with ", NrPerfectGroups(n), " groups\n");
    for k in [1 .. NrPerfectGroups(n)] do
      # a random conjugate of PerfectGroup(n,k), without stored attributes
      P := PerfectGroup(n, k);
      g := Random(SymmetricGroup(Maximum(1, LargestMovedPoint(P))));
      P := Group(List(GeneratorsOfGroup(P), x -> x^g), One(P));
      SetIsPerfectGroup(P, true);
      t := nsgi_Clock();
      id := PerfectId(P);
      t := nsgi_Clock() - t;
      Add(times, [t, [n, k]]);
      if id <> [n, k] then
        Add(failures, [n, k]);
        Print("#W  PerfectGroup(", n, ",", k, ") was identified as ", id, "\n");
      fi;
    od;
  od;

  Print("\n", Length(times), " groups, ", Length(failures),
        " wrong identifications\n");
  if times <> [] then
    Print("average time per group: ",
          Int(Round(1. * Sum(times, x -> x[1]) / Length(times))), " ms\n");
    multi := Filtered(times, x -> NrPerfectGroups(x[2][1]) > 1);
    if multi <> [] then
      Print("average time per group, orders with more than one group: ",
            Int(Round(1. * Sum(multi, x -> x[1]) / Length(multi))), " ms\n");
    fi;
    slowest := SortedList(times, function(a, b) return a[1] > b[1]; end);
    slowest := slowest{[1 .. Minimum(30, Length(slowest))]};
    Print("the ", Length(slowest), " slowest groups:\n");
    for i in [1 .. Length(slowest)] do
      Print(String(i, 3), ".  ", String(slowest[i][2], -16),
            String(slowest[i][1], 6), " ms\n");
    od;
  fi;
  return failures = [];
end);

##  Make PerfectId the preferred method for PerfectIdentification on the
##  orders it covers; for all other groups use GAP's methods.
InstallMethod(PerfectIdentification,
  "for perfect groups of an order covered by PerfectId",
  [IsGroup], 100,
  function(G)
    local id;
    if not IsFinite(G) or not nsgi_IsCatalogueOrder(Size(G))
       or not IsPerfectGroup(G) then
      TryNextMethod();
    fi;
    id := PerfectId(G);
    if id = fail then
      TryNextMethod();
    fi;
    return id;
  end);
