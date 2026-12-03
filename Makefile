.PHONY: verify paper lint
LATEXMK ?= latexmk
L4_JOBS ?= 1
L4_PROJECTS ?=
verify:
	python3 -B lean/verify.py --jobs $(L4_JOBS) $(if $(filter 1,$(L4_OFFLINE)),--offline) $(if $(filter 1,$(L4_PENDING_FOUNDATIONS_I)),--pending-foundations-i) $(if $(filter 1,$(L4_NO_TIMEOUT)),--no-timeout) $(foreach project,$(L4_PROJECTS),--project $(project)) $(if $(L4_RECEIPT_DIRECTORY),--receipt-directory "$(L4_RECEIPT_DIRECTORY)")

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
