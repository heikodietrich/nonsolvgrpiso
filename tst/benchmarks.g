#############################################################################
##
##  benchmarks.g                                       nonsolvgrpiso package
##
##  Benchmarking functions for debugging and runtime comparisons.  They are
##  not part of the package interface and are not documented in the manual.
##  Read this file with
##
##    Read(Filename(DirectoriesPackageLibrary("nonsolvgrpiso", "tst"),
##                  "benchmarks.g"));
##
##  PerfectId_MedianRuntimeTable([repetitions])
##    Benchmarks fresh random conjugates of every group in the PerfectId
##    catalogue and prints a horizontal table of median identification times
##    for orders 43008, 61440, 86016, 122880, 172032, and 230400, plus one
##    pooled median for all other groups (the table in Section 1.1 of the
##    manual).  Each repetition tests every catalogue group once.  The
##    default is ten repetitions (10,650 timed identifications, which may
##    take tens of minutes).  Returns a record with the repetition count,
##    the category medians in milliseconds, and the timing samples.
##
##  Compare_PerfectId([n][, k])
##    Compares PerfectId with GAP's standard PerfectIdentification method on
##    two fresh group objects generated from the same random conjugate of
##    PerfectGroup(n,k).  The PerfectId method installed for
##    PerfectIdentification is bypassed only for the second call.  Prints
##    whether both methods found the expected identifier [n,k], their
##    runtimes in milliseconds, and the speed-up factor (GAP runtime divided
##    by PerfectId runtime; a factor greater than one means that PerfectId
##    was faster), and returns these data in a record.  For an order not
##    covered by PerfectIdRange(), it prints a notice and returns fail.
##    With no arguments, an order is chosen uniformly at random from
##    [15360,30720,43008,61440,86016,122880,172032], and then a catalogue
##    index k; with one argument n, k is chosen uniformly at random.
##
#############################################################################

LoadPackage("nonsolvgrpiso");

PerfectId_MedianRuntimeTable := function(arg)
  local repetitions, orders, summaryOrders, samples, n, k, rep, P, g,
        masked, index, started, elapsed, identifier, medians, labels, i;

  if Length(arg) = 0 then
    repetitions := 10;
  elif Length(arg) = 1 and IsPosInt(arg[1]) then
    repetitions := arg[1];
  else
    Error("usage: PerfectId_MedianRuntimeTable([repetitions])");
  fi;

  orders := PerfectIdRange();
  summaryOrders := [43008, 61440, 86016, 122880, 172032, 230400];
  samples := List([1 .. 7], i -> []);
  for rep in [1 .. repetitions] do
    Print("median runtime table: repetition ", rep, " of ", repetitions, "\n");
    for n in orders do
      index := Position(summaryOrders, n);
      if index = fail then
        index := 7;
      fi;
      for k in [1 .. NrPerfectGroups(n)] do
        P := PerfectGroup(n, k);
        g := Random(SymmetricGroup(Maximum(1, LargestMovedPoint(P))));
        masked := Group(List(GeneratorsOfGroup(P), x -> x^g), One(P));
        SetIsPerfectGroup(masked, true);
        started := nsgi_Clock();
        identifier := PerfectId(masked);
        elapsed := nsgi_Clock() - started;
        if identifier <> [n, k] then
          Print("#W PerfectGroup(", n, ",", k,") identified as ",
                identifier, "\n");
        fi;
        Add(samples[index], elapsed);
      od;
    od;
  od;

  medians := List(samples, Median);
  labels := List(summaryOrders, String);
  Add(labels, "Other groups");
  Print("\n| Order | ", JoinStringsWithSeparator(labels, " | "), " |\n");
  Print("| Median identification time (ms) | ",
        JoinStringsWithSeparator(List(medians, String), " | "), " |\n");
  Print("\nOther groups pools all catalogue groups outside the six listed orders.\n");
  return rec(repetitions := repetitions, orders := summaryOrders,
             medians_ms := medians, samples_ms := samples);
end;

Compare_PerfectId := function(arg)
  local n, k, orders, P, S, g, gens, A, B, resultA, methods, i,
        resultB, started, runtimeB, speedup, coveredOrders;

  if Length(arg) = 0 then
    orders := [15360, 30720, 43008, 61440, 86016, 122880, 172032];
    n := Random(orders);
    k := Random([1 .. NrPerfectGroups(n)]);
  elif Length(arg) = 1 and IsPosInt(arg[1]) then
    n := arg[1];
    if NrPerfectGroups(n) = 0 then
      Error("there are no perfect groups of order ", n, " in the catalogue");
    fi;
    k := Random([1 .. NrPerfectGroups(n)]);
  elif Length(arg) = 2 and IsPosInt(arg[1]) and IsPosInt(arg[2]) then
    n := arg[1];
    k := arg[2];
  else
    Error("usage: Compare_PerfectId(), Compare_PerfectId(n), or Compare_PerfectId(n,k)");
  fi;

  if NrPerfectGroups(n) = 0 or k > NrPerfectGroups(n) then
    Error("PerfectGroup(", n, ",", k, ") is not in the perfect group catalogue");
  fi;

  coveredOrders := PerfectIdRange();
  if not n in coveredOrders then
    Print("PerfectGroup(", n, ",", k,
          ") not yet covered by PerfectId\n");
    return fail;
  fi;

  P := PerfectGroup(n, k);
  S := SymmetricGroup(Maximum(1, LargestMovedPoint(P)));
  g := Random(S);
  while g in P do
    g := Random(S);
  od;
  gens := List(GeneratorsOfGroup(P), x -> x^g);

  # Two separate GAP objects are built from exactly the same generator list.
  A := Group(gens, One(P));
  B := Group(gens, One(P));
  SetIsPerfectGroup(A, true);
  SetIsPerfectGroup(B, true);

  resultA := PerfectId(A, rec(IsPerfect := true, return_record := true));

  # The package method is the first applicable method. Calling the next
  # applicable method directly bypasses it for B only.
  methods := ApplicableMethod(PerfectIdentification, [B], 0, "all");
  if Length(methods) < 2 then
    Error("Compare_PerfectId: no lower-ranked PerfectIdentification method is available");
  fi;
  resultB := "TRY_NEXT_METHOD";
  started := nsgi_Clock();
  for i in [2 .. Length(methods)] do
    resultB := methods[i](B);
    if resultB <> "TRY_NEXT_METHOD" then
      break;
    fi;
  od;
  runtimeB := nsgi_Clock() - started;
  if resultB = "TRY_NEXT_METHOD" then
    Error("Compare_PerfectId: no lower-ranked method returned a result");
  fi;

  if resultA.runtime_ms = 0 then
    speedup := fail;
  else
    speedup := 1. * runtimeB / resultA.runtime_ms;
  fi;

  Print("PerfectGroup(", n, ",", k, ")\n\n");
  if resultA.identifier = [n, k] and resultB = [n, k] then
    Print("same Id [", n, ",", k,
          "] found by both PerfectId and PerfectIdentification\n\n");
  elif resultA.identifier <> resultB then
    Print("different Ids found: PerfectId returned ", resultA.identifier,
          " and PerfectIdentification returned ", resultB, "\n\n");
  else
    Print("both methods returned ", resultA.identifier,
          ", but the expected Id is [", n, ",", k, "]\n\n");
  fi;
  if speedup = fail then
    Print("speed-up factor: unavailable (PerfectId runtime rounded to 0 ms)\n\n");
  elif speedup >= 1. then
    Print("PerfectId was ", Round(10. * speedup) / 10., " times faster\n\n");
  else
    Print("PerfectId was ", Round(10. / speedup) / 10., " times slower\n\n");
  fi;
  Print("PerfectId: identifier=", resultA.identifier,
        ", runtime=", resultA.runtime_ms, " ms\n");
  Print("GAP PerfectIdentification: identifier=", resultB,
        ", runtime=", runtimeB, " ms\n");

  return rec(order := n, index := k,
             identifier_PerfectId := resultA.identifier,
             runtime_PerfectId_ms := resultA.runtime_ms,
             identifier_GAP := resultB, runtime_GAP_ms := runtimeB,
             speedup := speedup,
             groups_are_distinct := not IsIdenticalObj(A, B));
end;
