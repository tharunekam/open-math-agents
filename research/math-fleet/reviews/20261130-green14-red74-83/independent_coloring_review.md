# Independent refutation of the red-74, red-83 branch

The restricted Boolean coloring of 0 through 217 is impossible. A proof-producing DPLL search and a separately written trace checker both obtained this result from the literal arithmetic-progression clauses. The search uses ordinary point arrays, clauses and binary splits, independently of the Lean lookup tables and bit-packed checker.

A positive variable denotes a red point. Each three-term progression contributes one clause requiring a blue point. Each fifteen-term progression contributes one clause requiring a red point. The fixed red points are 74, 83, 108, 112 and 217, and the three blue points are 109, 110 and 111. This gives 11,772 negative clauses, 1,590 positive clauses and eight units.

The C++ program enumerates progressions by first point and difference. The Python checker reconstructs them using their first two distinct points. For every unit step it checks the reason clause has exactly one unassigned point and every remaining literal is false. For a terminal clause it checks every literal is false. Each split assigns an uncolored variable in both directions and fully checks both subtrees. The checker verified 2,068,345 unit implications, 50,430 binary splits and 50,431 contradiction leaves. Maximum split depth was 28. The uncompressed proof trace SHA-256 is b23cc9421421bf0923f1b6b76d2f0adeae49e93f10be0078cb26ec723694dcfd.

The reduction H1 follows by extending any putative coloring on 0 through 216 by red at 217. No new blue progression can end at a red point. A new red triple must end at 217 and its first two entries supply exactly the requested witness, with common difference between 1 and 108. The independent check covers only this red-74 and red-83 branch and is separate from Lean kernel execution.

To reproduce, compile independent_coloring_dpll.cpp with g++ -std=c++17 -O2. Running it creates independent_coloring.trace. Run python check_coloring_trace.py independent_coloring.trace, or use the compressed proof trace distributed alongside the verifier.
