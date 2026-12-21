# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# `make` builds safecc.pdf with tectonic; `make numbers` regenerates
# generated/ (needs the Lean build).
.PHONY: all numbers clean
all:
	../scripts/paper.sh
numbers:
	../scripts/paper-numbers.sh
clean:
	rm -f safecc.pdf *.aux *.log *.bbl *.blg *.out *.toc
