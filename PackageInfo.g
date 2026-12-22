#
# NonsolvGrpIso: Identification and isomorphisms for non-solvable groups
#
#
SetPackageInfo( rec(

PackageName := "NonsolvGrpIso",
Subtitle := "Identification and isomorphisms for non-solvable groups",
Version := "1.5dev",
Date := "22/12/2026", # dd/mm/yyyy format
License := "GPL-2.0-or-later",

Persons := [
  rec(
    FirstNames := "Claude",
    LastName := "Archer",
    Email := "claudearcher@yahoo.fr",
    IsAuthor := true,
    IsMaintainer := true,
    Place := "Brussels, Belgium",
  ),
  rec(
    FirstNames := "Heiko",
    LastName := "Dietrich",
    Email := "heiko.dietrich@monash.edu",
    GitHubUsername := "heikodietrich",
    IsAuthor := true,
    IsMaintainer := true,
    Place := "Clayton, VIC, Australia",
    Institution := "School of Mathematics, Monash University",
  ),
],

SourceRepository := rec( Type := "git",
                         URL := "https://github.com/heikodietrich/nonsolvgrpiso" ),
IssueTrackerURL := Concatenation( ~.SourceRepository.URL, "/issues" ),
PackageWWWHome  := "https://heikodietrich.github.io/nonsolvgrpiso/",
PackageInfoURL  := Concatenation( ~.PackageWWWHome, "PackageInfo.g" ),
README_URL      := Concatenation( ~.PackageWWWHome, "README.md" ),
ArchiveURL      := Concatenation( ~.SourceRepository.URL,
                                  "/releases/download/v", ~.Version,
                                  "/", ~.PackageName, "-", ~.Version ),

ArchiveFormats := ".tar.gz",

BannerString := Concatenation(
  "NonsolvGrpIso ", ~.Version, " - ", ~.Subtitle, "\n",
  "by Claude Archer and Heiko Dietrich\n" ),

AbstractHTML   :=
  "Constructive and non-constructive isomorphism tests for finite \
non-solvable groups whose perfect residuum lies in a class of perfect groups \
that contains PSL(2,p) and SL(2,p), the identification of perfect groups \
of order less than 2000000 (except for seven orders) in the library of perfect \
groups, and hybrid groups, which represent a finite non-solvable group by a \
perfect permutation group and a solvable pc group.",

PackageDoc := rec(
  BookName  := "NonsolvGrpIso",
  ArchiveURLSubset := ["doc"],
  HTMLStart := "doc/chap0_mj.html",
  PDFFile   := "doc/manual.pdf",
  SixFile   := "doc/manual.six",
  LongTitle := "Identification and isomorphisms for non-solvable groups",
),

Dependencies := rec(
  GAP := ">= 4.16.1",
  NeededOtherPackages := [ [ "anupq", ">= 3.3" ], [ "autpgrp", ">= 1.11" ],
                           [ "CRISP", ">= 1.4.8" ], [ "recog", ">= 1.4" ],
                           [ "tomlib", ">= 1.2" ] ],
  SuggestedOtherPackages := [ ],
  ExternalConditions := [ ],
),

AvailabilityTest := ReturnTrue,

TestFile := "tst/testall.g",

Keywords := [ "isomorphism testing", "non-solvable groups", "perfect groups",
              "perfect residuum", "identification", "hybrid groups" ],

));
