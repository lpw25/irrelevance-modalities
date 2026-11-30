.PHONY: all clean

all: CoqMakefile
	$(MAKE) -f CoqMakefile

CoqMakefile: _CoqProject
	coq_makefile -f _CoqProject -o CoqMakefile

clean:
	if [ -f CoqMakefile ]; then $(MAKE) -f CoqMakefile cleanall; fi
	rm -f CoqMakefile CoqMakefile.conf .CoqMakefile.d
