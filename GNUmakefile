VERSION = devel
#PML_OPTIONS = --quiet --timed
PML_OPTIONS = --silent --timed

# Main target.
# Compare the flow graph with what the evaluation does.
.PHONY: flow_tests
flow_tests: tests
	tests/flow_graph.sh tests/*.pml tests/compute/*.pml

.PHONY: all
all: bin

.PHONY: bin
bin:
	@dune build

# Documentation.
.PHONY: book
book: book/pml_book.pdf

book/pml_book.pdf: book/biblio.bib book/pml.py $(shell find book -name "*.tex")
	@rm -rf book/_minted*
	@cd book && rubber --unsafe -W all --module xelatex pml_book.tex

# Checks on the source code.
check:
	@sh tools/sanity_check.sh

# Lib target (PML handles the dependencies).
LIB_FILES = $(shell find lib -name "*.pml")
LIB_PMI   = $(LIB_FILES:.pml=.pmi)
# Number of files compiled at the same time.
JOBS = $(shell getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)
.PHONY: lib
lib: $(LIB_FILES)
	dune exec -- pml -j $(JOBS) $(PML_OPTIONS) $(LIB_FILES)


# Book test target, testing pml code in the book
.PHONY: book_tests
TEXPML= book/part1_doc/basics.pml \
        book/part1_doc/subtype.pml \
        book/part1_doc/dependent.pml \
        book/part1_doc/advanced.pml \
        book/part1_doc/solutions.pml
book_tests: lib $(TEXPML)
	dune exec -- pml -j $(JOBS) $(PML_OPTIONS) $(TEXPML)

# Test target.
.PHONY: tests
TEST_FILES = $(shell find examples tests -name "*.pml" ! -path "tests/gc/*" ! -path "tests/annotations/*" ! -path "tests/refused/*" ! -path "tests/c/refused/*")
tests: lib $(TEST_FILES)
	dune exec -- pml -j $(JOBS) $(PML_OPTIONS) $(TEST_FILES)
	tests/refused.sh
	tests/interrupt.sh

# Compile programs and run them (needs LLVM).
.PHONY: compile_tests
compile_tests: tests
	tests/compile.sh tests/compute/*.pml
	tests/annotations.sh
	tests/c.sh
	tests/wrong_proofs.py

.PHONY: all
all: lib tests book_tests

# target to mesure time
.PHONY: time
time: bin
	@find . -name \*.pmi -exec rm {} \;
	@/usr/bin/time -f "Finished in %E at %P with %MKb of RAM" make -s tests

.PHONY: clean_pmi
clean_pmi:
	@find . -name \*.pmi -exec rm {} \;

.PHONY: clean_mem
clean_mem: clean_pmi
	@find . -name \*.mem ! -path ./tests/mccarthy91.mem -exec rm {} \;

# Cleaning targets.
.PHONY: clean
clean: clean_pmi
	@dune clean
	@rm -f $(TEXPML)

distclean: clean clean_mem
	@rm -rf book/_minted* book/pml_book.pygmented book/pml_book.pyg
	@find . -type f -name "*~" -exec rm {} \;
	@find . -type f -name \#\* -exec rm {} \;
	@find . -type f -name .\#\* -exec rm {} \;
	@cd book && rubber --clean --module xelatex pml_book.tex

# Install, after "make" or "make bin lib". It only copies files, with their dates: what is compiled stays valid.
PREFIX = /usr/local
BINDIR = $(DESTDIR)$(PREFIX)/bin
LIBDIR = $(DESTDIR)$(PREFIX)/lib/pml
PML_EXE = _build/default/src/pml.exe

.PHONY: install
install:
	@test -f $(PML_EXE) && test -f lib/bool.pmi || { echo 'Run "make bin lib" before.'; exit 1; }
	mkdir -p $(BINDIR) $(LIBDIR)/lib
	cp $(PML_EXE) $(BINDIR)/pml
	chmod 755 $(BINDIR)/pml
	(cd lib && tar cf - `find . -name '*.pml' -o -name '*.pmi' -o -name '*.h'`) | (cd $(LIBDIR)/lib && tar xpof -)
	chmod -R u=rwX,go=rX $(LIBDIR)/lib

.PHONY: uninstall
uninstall:
	rm -rf $(BINDIR)/pml $(LIBDIR)/lib
	-rmdir $(LIBDIR)

# Release.
.PHONY: release
release: distclean
	git push origin
	git tag -a pml_$(VERSION)
	git push origin pml_$(VERSION)

%.pml: %.tex
	dune exec -- extract_pmlcode $< $@
