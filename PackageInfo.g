#
# NonsolvGrpIso: Identification and isomorphisms for non-solvable groups
#
#
SetPackageInfo( rec(

PackageName := "NonsolvGrpIso",
Subtitle := "Identification and isomorphisms for non-solvable groups",
Version := "1.0.0",
Date := "22/11/2026", # dd/mm/yyyy format
License := "GPL-2.0-or-later",

Persons := [
  rec(
    FirstNames := "Claude",
    LastName := "Archer",
    Email := "claudearcher@yahoo.fr",
    IsAuthor := true,
    IsMaintainer := true,
  ),
  rec(
    FirstNames := "Heiko",
    LastName := "Dietrich",
    Email := "heiko.dietrich@monash.edu",
    IsAuthor := true,
    IsMaintainer := true,
  ),
],

SourceRepository := rec( Type := "git",
                         URL := "https://github.com/heikodietrich/nonsolvgrpiso" ),
IssueTrackerURL := Concatenation( ~.SourceRepository.URL, "/issues" ),
PackageWWWHome  := "https://heikodietrich.github.io/nonsolvgrpiso/",
PackageInfoURL  := Concatenation( ~.PackageWWWHome, "PackageInfo.g" ),
README_URL      := Concatenation( ~.PackageWWWHome, "README.md" ),
ArchiveURL      := Concatenation( ~.SourceRepository.URL, "/releases/download/v",
                                  ~.Version, "/nonsolvgrpiso-", ~.Version ),

ArchiveFormats := ".tar.gz",

BannerString := Concatenation(
  "NonsolvGrpIso ", ~.Version, " - ", ~.Subtitle, "\n",
  "by Claude Archer and Heiko Dietrich\n" ),

AbstractHTML   :=
  "Constructive and non-constructive isomorphism tests for finite \
non-solvable groups whose perfect residuum lies in a class of perfect groups \
that contains PSL(2,p) and SL(2,p), and the identification of perfect groups \
of order less than 2000000 (except for seven orders) in the library of perfect \
groups.",

PackageDoc := rec(
  BookName  := "NonsolvGrpIso",
  ArchiveURLSubset := ["doc"],
  HTMLStart := "doc/chap0.html",
  PDFFile   := "doc/manual.pdf",
  SixFile   := "doc/manual.six",
  LongTitle := "Identification and isomorphisms for non-solvable groups",
),

Dependencies := rec(
  GAP := ">= 4.13",
  NeededOtherPackages := [ [ "autpgrp", ">= 1.11" ], [ "CRISP", ">= 1.4.8" ],
                           [ "recog", ">= 1.4" ] ],
  SuggestedOtherPackages := [ [ "anupq", ">= 3.3" ] ],
  ExternalConditions := [ ],
),

AvailabilityTest := function()
  local anupqInfo;

  # ANUPQ is suggested and should still load automatically, but its banner
  # duplicates the nonsolvgrpiso announcement.  This test runs before GAP
  # loads dependencies, so the banner can be suppressed for this load only.
  if IsBound(GAPInfo.PackagesInfo.anupq) then
    for anupqInfo in GAPInfo.PackagesInfo.anupq do
      if IsBound(anupqInfo.BannerFunction)
         and not IsBound(anupqInfo.NonsolvGrpIsoOriginalBannerFunction) then
        anupqInfo.NonsolvGrpIsoOriginalBannerFunction :=
            anupqInfo.BannerFunction;
        anupqInfo.BannerFunction := function(info)
          info.BannerFunction := info.NonsolvGrpIsoOriginalBannerFunction;
          Unbind(info.NonsolvGrpIsoOriginalBannerFunction);
          return "";
        end;
      fi;
    od;
  fi;
  return true;
end,

TestFile := "tst/testall.g",

Keywords := [ "isomorphism testing", "non-solvable groups", "perfect groups",
              "perfect residuum", "identification" ],

));
