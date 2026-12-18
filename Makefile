MAKEFLAGS += -r -k -j$(shell nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 1)

LPO_MK := lpo.mk

LP := $(shell ls *.lp)
LPO := $(LP:%=%o)

.PHONY: default
default: $(LPO)

LP_OPTIONS = -c -v 0

%.lpo: %.lp
	@echo lambdapi check $< ...
	@lambdapi check $(LP_OPTIONS) $<

include $(LPO_MK)

$(LPO_MK): $(LP)
	@echo create/update $@ ...
	@lambdapi depend $^ > $@

.PHONY: clean
clean:
	-find . -maxdepth 1 -name '*.lpo' -delete
	-rm -f $(LPO_MK)

.PHONY: install
install: lambdapi.pkg $(LP) $(LPO)
	@echo lambdapi install ...
	@set -e; \
	 staging=$$(mktemp -d); \
	 trap 'rm -rf "$$staging"' EXIT; \
	 cp -p lambdapi.pkg $(LP) $(LPO) "$$staging/"; \
	 cd "$$staging"; \
	 lambdapi install

.PHONY: uninstall
uninstall: lambdapi.pkg
	@echo lambdapi uninstall ...
	@lambdapi uninstall

.PHONY: print-undefined
print-undefined: $(LP:%=%-undefined)

%.lp-undefined: %.lp
	lambdapi undefined $<
