##########################################################################
#  This file is part of BINSEC.                                          #
#                                                                        #
#  Copyright (C) 2026-2027                                               #
#    CEA (Commissariat à l'énergie atomique et aux énergies              #
#         alternatives)                                                  #
#                                                                        #
#  You can redistribute it and/or modify it under the terms of the GNU   #
#  Lesser General Public License as published by the Free Software       #
#  Foundation, version 2.1.                                              #
#                                                                        #
#  It is distributed in the hope that it will be useful,                 #
#  but WITHOUT ANY WARRANTY; without even the implied warranty of        #
#  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the         #
#  GNU Lesser General Public License for more details.                   #
#                                                                        #
#  See the GNU Lesser General Public License version 2.1                 #
#  for more details (enclosed in the file licenses/LGPLv2.1).            #
#                                                                        #
##########################################################################

.PHONY: all build install test test-fast clean

all: build

build:
	@dune build @install

test:
	GREYSYNTH_REQUIRE_SOLVER=1 dune runtest
	python3 test/audit_test.py
	python3 -m unittest scripts/test_adapt_dataset.py

test-fast:
	GREYSYNTH_REQUIRE_SOLVER=1 dune runtest test/parser_test.exe test/proof_test.exe test/sample_evaluator_test.exe test/synth_backends_test.exe test/round101_test.exe test/round103_test.exe test/round104_test.exe test/round105_test.exe test/round106_test.exe test/round107_test.exe test/round108_test.exe test/round109_test.exe test/round111_test.exe test/round113_test.exe test/round114_test.exe test/round115_test.exe --force
	python3 test/audit_test.py
	python3 -m unittest scripts/test_adapt_dataset.py

install:
	dune install
	
clean:
	dune clean
