AUTOSUBST ?= autosubst

all: Makefile.coq
	$(MAKE) -f Makefile.coq

clean: Makefile.coq
	$(MAKE) -f Makefile.coq clean

Makefile.coq: _CoqProject
	rocq makefile -f _CoqProject -o Makefile.coq

autosubst:
	$(AUTOSUBST) -f -s urocq -v ge813 -p ./theories/autosubst/Ast_preamble.v -o ./theories/autosubst/Ast.v ./theories/autosubst/Ast.sig
	# The syntax is part of the functor over the universe levels (Levels.v).
	sed -i '/^From Stdlib Require Import Setoid Morphisms Relation_Definitions./a Module Make (Import L : Levels).' ./theories/autosubst/Ast.v
	printf '\nEnd Make.\n' >> ./theories/autosubst/Ast.v
	# Remove the printing-only notations s[sigma] and var (see SubstNotations.v).
	sed -i '/^Notation "s \[ sigma_term \]"/,+1d; /^Notation "\x27var\x27" := var/d' ./theories/autosubst/Ast.v

force _CoqProject Makefile: ;

%: Makefile.coq force
	@+$(MAKE) -f Makefile.coq $@

.PHONY: all clean autosubst
