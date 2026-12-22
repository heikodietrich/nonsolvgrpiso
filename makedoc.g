#############################################################################
##
##  makedoc.g                                          nonsolvgrpiso package
##
##  This file is a script which compiles the package manual from the
##  comments in gap/isom_in_P/nonsolviso_in_P.gd, gap/perfectid/perfectid.gd
##  and gap/hybrid/hybrid.gd, and extracts the examples of the manual
##  into tst/nonsolvgrpiso*.tst:
##
##    gap makedoc.g
##
if fail = LoadPackage("AutoDoc", ">= 2019.04.10") then
  Error("AutoDoc version 2019.04.10 or newer is required");
fi;

AutoDoc(rec(
  autodoc := rec(
    files := [ "gap/isom_in_P/nonsolviso_in_P.gd",
               "gap/perfectid/perfectid.gd",
               "gap/hybrid/hybrid.gd" ],
    scan_dirs := [ ],
  ),
  scaffold := rec(MainPage := true, bib := "nonsolvgrpiso.bib",
    TitlePage := rec(Copyright := Concatenation(
      "&copyright; 2026 by Claude Archer and Heiko Dietrich<P/>",
      "&NonsolvGrpIso; is free software; you can redistribute it and/or ",
      "modify it under the terms of the GNU General Public License as ",
      "published by the Free Software Foundation; either version 2 of the ",
      "License, or (at your option) any later version.")),
    # &calP; is the class \mathcal{P} of perfect groups
    entities := rec(calP := Concatenation(
      "<Alt Only=\"LaTeX\"><M>\\mathcal{P}</M></Alt>",
      "<Alt Not=\"LaTeX\">\360\235\222\253</Alt>"))),
  gapdoc := rec(LaTeXOptions := rec(
    LateExtraPreamble := "\\geometry{top=22mm}\n",
  )),
  extract_examples := true,
));
QUIT;
