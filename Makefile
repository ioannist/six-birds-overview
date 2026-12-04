.PHONY: verify checks check check-theorems check-paper check-quick check-inputs checks-docs paper lint
LATEXMK ?= latexmk
L4_JOBS ?= 1
L4_PROJECTS ?=
QUICK_MINUTES ?= 15
# Parallel builds for the paper-level checks (0: chosen from CPUs and memory, at most 4);
# each build gets cpus/jobs Lean threads (at most 8).
PAPER_JOBS ?= 0
L4_VERIFY = python3 -B lean/verify.py
L4_RUN_OPTIONS = --jobs $(L4_JOBS) $(if $(filter 1,$(L4_KEEP_BUILDS)),--keep-builds) $(if $(filter 1,$(L4_OFFLINE)),--offline) $(if $(filter 1,$(L4_NO_TIMEOUT)),--no-timeout) $(if $(L4_RECEIPT_DIRECTORY),--receipt-directory "$(L4_RECEIPT_DIRECTORY)")
verify:
	$(L4_VERIFY) $(if $(filter 1,$(L4_CHECK_INPUTS)),--check-inputs,$(L4_RUN_OPTIONS) $(if $(filter 1,$(L4_PENDING_FOUNDATIONS_I)),--pending-foundations-i) $(foreach project,$(L4_PROJECTS),--project $(project)))

checks:
	python3 -B lean/checks.py

check:
	@if [ -z "$(strip $(UNIT) $(CLAIM))" ]; then echo 'Usage: make check UNIT=<unit> or make check CLAIM=<claim>' >&2; exit 2; fi
	$(L4_VERIFY) $(L4_RUN_OPTIONS) $(foreach unit,$(UNIT),--unit $(unit)) $(foreach claim,$(CLAIM),--claim $(claim))

check-theorems:
	$(L4_VERIFY) $(subst --jobs $(L4_JOBS),--jobs $(PAPER_JOBS),$(L4_RUN_OPTIONS)) --set theorems

check-paper:
	$(L4_VERIFY) $(subst --jobs $(L4_JOBS),--jobs $(PAPER_JOBS),$(L4_RUN_OPTIONS)) --set paper

check-quick:
	$(L4_VERIFY) $(L4_RUN_OPTIONS) --quick $(QUICK_MINUTES)

check-inputs:
	$(L4_VERIFY) --check-inputs

checks-docs:
	python3 -B lean/checks.py --write-readme

paper:
	cd paper/manuscript && $(LATEXMK) $(if $(wildcard paper/manuscript/main.synctex.gz),,-g) -pdf -synctex=1 -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
	@if test -f paper/prep/tools/lint.py; then python3 -B paper/prep/tools/lint.py --check-fls paper/manuscript/main.fls; fi
	@if test -f paper/supplement/main.tex; then \
		(cd paper/supplement && $(LATEXMK) $(if $(wildcard paper/supplement/main.synctex.gz),,-g) -pdf -synctex=1 -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex) && \
		if test -f paper/prep/tools/lint.py; then python3 -B paper/prep/tools/lint.py --check-fls paper/supplement/main.fls; fi; \
	fi

lint: paper
	python3 -B paper/prep/tools/lint.py
	python3 -B paper/prep/tools/p4.py --report
