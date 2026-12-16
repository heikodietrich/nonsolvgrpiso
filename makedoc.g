#############################################################################
##
##  makedoc.g                                          nonsolvgrpiso package
##
##  Builds the manual in doc/ from the comments in the files
##  gap/isom_in_P/nonsolviso_in_P.gd, gap/perfectid/perfectid.gd and
##  gap/hybrid/hybrid.gd, and extracts the examples of the manual into
##  tst/nonsolvgrpiso*.tst:
##
##    gap makedoc.g
##
##  Only the files used by GAP's help system are kept: manual.six (index),
##  chap*.txt (text), chap*.html with manual.css and manual.js (browser),
##  manual.pdf, and manual.lab (references from other manuals), and the
##  source of the bibliography, nonsolvgrpiso.bib.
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

# AutoDoc always produces an additional MathJax version of the HTML pages.
# Build the manual once more without it.  Newer versions of AutoDoc call the
# main file _main.xml, older ones NonsolvGrpIso.xml.
main := First(["_main", "NonsolvGrpIso"],
              f -> IsExistingFile(Concatenation("doc/", f, ".xml")));
MakeGAPDocDoc("doc", main, [], "NonsolvGrpIso");
GAPDocManualLabFromSixFile("NonsolvGrpIso", "doc/manual.six");

# Remove the intermediate files.
for file in DirectoryContents("doc") do
  if ForAny([".aux", ".bbl", ".blg", ".brf", ".idx", ".ilg", ".ind", ".log", ".out",
             ".pnr", ".tex", ".toc", ".xml", "_mj.html"],
            ext -> EndsWith(file, ext))
     or file in ["chooser.html", "dark.css", "lefttoc.css", "nocolorprompt.css",
                 "ragged.css", "rainbow.js", "times.css", "toggless.css",
                 "toggless.js"] then
    RemoveFile(Filename(Directory("doc"), file));
  fi;
od;
QUIT;
