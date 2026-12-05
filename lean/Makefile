# Makefile to translate lp files to lean

# Because, in Lambdapi, the definitions/proofs of opaque symbols is
# not recorded in lpo files, and the stt_lean export works on
# non-elaborated terms, to translate lp files to lean, for the moment,
# we need to proceed in several steps:

# 1) we remove the "opaque" keywords
# 2) we translate lp files to fully elaborated dk files
# 3) we translate dk files to lean files

# These intermediate steps could be removed in the future by allowing
# the translation of lp files to lean after elaboration.

MAKEFLAGS += -r -k -j$(shell nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 1)

.PREFIX:

.PHONY: default
default:
	$(MAKE) lp
	$(MAKE) dk
#	$(MAKE) INCLUDE_DKO_MK=1 dko
	$(MAKE) lean
	$(MAKE) olean

##############################################################################
# generation of patched lp files

# 1) We remove the "opaque" keywords so that proofs are recorded.
# 2) We rename the root_path so that it does not clash with Lean's Stdlib.
# 3) Set.lp is renamed to Sets.lp because "Require Set" fails in Lean.
# 4) Prop.lp is renamed to Props.lp because "Require Prop" fails in Lean.

LPFILES := $(shell ls ../*.lp | sed -e 's/..\///g' -e 's/Set\.lp/Sets.lp/' -e 's/Prop\.lp/Props.lp/')

.PHONY: lp
lp: lambdapi.pkg $(LPFILES)

lambdapi.pkg: ../lambdapi.pkg
	sed -e 's/Stdlib/Lambdapi/' $< > $@

SED := sed -e 's/^opaque //' -e 's/ Stdlib\./ Lambdapi./g'

Sets.lp: ../Set.lp
	$(SED) $< > $@

Props.lp: ../Prop.lp
	$(SED) $< > $@

%.lp: ../%.lp
	$(SED) -e 's/\.Set\([ ;]\)/.Sets\1/' -e 's/\.Prop\([ ;]\)/.Props\1/' $< > $@

KEEP := encoding mapping renaming
EXCEPT := $(KEEP:%=-a ! -name %.lp)

.PHONY: clean-lp
clean-lp: clean-dk
	-find . -name '*.lp' $(EXCEPT) -delete

##############################################################################
# generation of dk files

DKFILES := $(LPFILES:%.lp=%.dk)

.PHONY: dk
dk: $(DKFILES)

%.dk: %.lp
	lambdapi export -o dk -w -v 0 $< > $@

.PHONY: clean-dk
clean-dk: clean-dko clean-lean
	-find . -name '*.dk' -delete
	-rm -f dko.mk

##############################################################################
# verification of dk files (optional)

.PHONY: dko
dko: $(DKFILES:%.dk=%.dko)

DKCHECK := lambdapi check -v 0 -w #dk check -e

%.dko: %.dk
	$(DKCHECK) $<

ifeq ($(INCLUDE_DKO_MK),1)
include dko.mk

dko.mk: $(DKFILES)
	dk dep -q $^ > $@
endif

.PHONY: clean-dko
clean-dko:
	-find -name '*.dko' -delete

##############################################################################
# generate renaming.lp to handle names that are invalid in lean

renaming.lp: renaming renaming.sed /tmp/invalid-names
	./renaming < /tmp/invalid-names > $@

# sort -u does not work properly with Unicode characters on MacOS!
/tmp/invalid-names: $(DKFILES:%.dk=/tmp/%.dk-invalid-names)
	@cat $^ | LC_ALL=C.UTF-8 sort | sed '$$!N; /^\(.*\)\n\1$$/!P; D' > $@

EXPORT := lambdapi export -w -v 0 -o stt_lean --encoding encoding.lp --mapping mapping.lp

/tmp/%.dk-invalid-names: encoding.lp mapping.lp %.dk
	@echo check names in $*.dk ...
	@$(EXPORT) --only-check-names $*.dk > $@

##############################################################################
# generation of lean files

LEANFILES := Lambdapi.lean $(DKFILES:%.dk=Lambdapi/%.lean)

.PHONY: lean
lean: Lambdapi $(LEANFILES)

Lambdapi:
	mkdir -p $@

Lambdapi.lean: $(DKFILES)
	for f in $(DKFILES); do echo import Lambdapi.$${f%.dk}; done > $@

Lambdapi/%.lean: encoding.lp mapping.lp renaming.lp %.dk
	@echo lambdapi export -o stt_lean $*.dk > $@
	@$(EXPORT) --requiring Lambdapi.mapping --use-notations --renaming renaming.lp $*.dk > $@ || (rm -f $@; exit 1)

.PHONY: clean-lean
clean-lean: clean-olean
	-rm -rf Lambdapi Lambdapi.lean

##############################################################################
# verification of lean files

.PHONY: olean
olean: lake-manifest.json
	lake build

lake-manifest.json: lakefile.toml lean-toolchain
	lake update

.PHONY: clean-olean
clean-olean:

##############################################################################
# cleaning every thing

.PHONY: clean
clean: clean-lp
