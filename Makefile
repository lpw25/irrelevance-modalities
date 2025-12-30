.PHONY: all clean

MAIN = paper

all: $(MAIN).pdf

$(MAIN).pdf: $(MAIN).tex references.bib
	latexmk -pdf -interaction=nonstopmode $(MAIN).tex

clean:
	latexmk -C
	rm -f *.bbl *.run.xml

watch:
	latexmk -pdf -pvc -interaction=nonstopmode $(MAIN).tex
