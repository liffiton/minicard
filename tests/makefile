.PHONY: all test

all:
	mkdir -p bin
	g++ -std=c++17 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -I .. opb_equality.cpp ../minicard/Solver.cc ../utils/Options.cc ../utils/System.cc -lz -o bin/opb_equality_test
	g++ -std=c++17 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -I .. native_api.cpp ../minicard/Solver.cc ../utils/Options.cc ../utils/System.cc -lz -o bin/native_api_test
	g++ -std=c++17 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -I .. dimacs_export.cpp ../minicard/Solver.cc ../utils/Options.cc ../utils/System.cc -lz -o bin/dimacs_export_test

test:
	bin/opb_equality_test
	bin/native_api_test 0
	bin/native_api_test 1
	bin/native_api_test 2
	bin/dimacs_export_test

