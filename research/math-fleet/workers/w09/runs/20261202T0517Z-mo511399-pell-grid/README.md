# A bounded search for six square values

**Andrej Dujella’s Problem 1.5 remains unresolved by this search.** It asks whether three distinct positive integers a, b, c can make (ax+1)(bx+1)(cx+1) a square at six distinct positive integers x. Our largest certified count was five, attained by examples already in Dujella’s list. [Problem 1.5, December 1, 2026 edition](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf) · [Original question](https://mathoverflow.net/questions/511399/integer-points-on-elliptic-curves-of-special-form) · [Registered Lean statement](registered-statement.lean)

## Search and results

1. **Prescribe two inputs.** For positive u < v we generated coefficients a satisfying au+1 = k s² and av+1 = l t² with small, generally nontrivial squarefree k and l. Every solution obeys ul t² − vk s² = u − v. Given a Pell unit P + Q√(uvkl), the recurrence sends (s,t) to (Ps+Qult, Pt+Qvks). We used both initial signs of s and retained positive integral coefficients. Combining three coefficient orbits for which the product of the three k values and the product of the three l values are squares produces both prescribed inputs. This permits individual factors to be nonsquares.
2. **Look for further abscissae.** For each triple, quadratic residues at forty primes filtered additional inputs. Every surviving point was tested by integer square root. Signed additions on the associated elliptic curve provided further candidates, checked back in the original equation. The smaller run tested 79,209 triple occurrences. The larger run visited all 91 pairs with 1≤u<v≤14, used seeds a≤40,000, squareclasses ≤120, at most ten Pell steps and generated coefficients ≤10³⁶. It tested 1,249,358 triple occurrences and all prospective third inputs 1≤x≤1,000, followed by the specified addition search. Among the retained records, 42 distinct coefficient triples had at least four inputs, including three previously published five-input examples. Those three were (1,2,53), (1,5,26), and (5,24,3749), credited to Vinko Petričević by Dujella. A complementary low-word search also included potentially large integral abscissae directly from chords of the two prescribed points. [Larger run](pell-grid-2.jsonl) · [Chord search](chords-2.jsonl)
3. **Extend the large four-input cases.** We made the retained triples primitive by dividing the coefficients by their gcd and multiplying the abscissae by it. For nine resulting triples with largest coefficient above 20,000, an exhaustive finite scan through x=10¹⁵ returned exactly four solutions apiece. Any squarefree part k of ax+1 must divide the radical of (b−a)(c−a) and be coprime to a. Indeed any prime having odd exponent in ax+1 must appear in one other factor, so it divides a coefficient difference. We therefore enumerated every admissible k and every s with k s²=ax+1 in range, then tested k(bx+1)(cx+1) for being a square. Small-prime congruences only exclude nonresidues. GMP performs each final square test. [Inputs](extend-2.in) · [All results](extend-2.out)
4. **Vary one coefficient while keeping three witnesses.** For a prescribed triple of old abscissae p,q,r, put F(T)=(pT+1)(qT+1)(rT+1). To replace one old coefficient e, we searched the quadratic twist Y²=F(e)F(T), which has the known point (e,F(e)). We tested small rational points and sums in the coset P+2Q+2R, as well as torsion translates. We required the rational denominators to divide the common divisor of the retained abscissae and checked all original products by integer square root after rescaling to primitive integer coefficients. This covered 705 three-witness choices with distinguished coefficient across 46 seed triples. The three resulting distinct coefficient triples produced counts three, four and four after further checks. [Mutation results](mutations.json)

The largest four-point triple in the basic grid was (24,355,2881472899). Its exact certificates illustrate the search output.

| x | Positive square root |
| ---: | ---: |
| 1 | 5,064,100 |
| 2 | 14,169,519 |
| 950 | 145,085,042,949 |
| 338,201 | 974,517,015,914,700 |

The first, second and fourth stages use finite, nonexhaustive parameter choices. The third stage is exhaustive only for its nine specified coefficient triples and its stated finite x bound. These results neither supply a sixth value nor give a uniform upper bound. The current public case and filing snapshot is summarized with its actual index timestamp. [Status receipt](status/summary.json)

## Reproduce the calculations

Run from this directory with Python, NumPy, SymPy, g++, and GMP development headers. The stage outputs below use alternative filenames to preserve the archived runs. Each JSONL file records its numerical parameters. The validation script compares the filtered scan with naive enumeration in 286 small independent boxes and checks every stored positive certificate.

```bash
python pell_grid.py --output replay-grid-1.jsonl
python pell_grid.py --inputs 14 --classes 120 --seed 40000 --powers 10 --cap 1000000000000000000000000000000000000 --xmax 1000 --output replay-grid-2.jsonl
python fast_chords.py --output replay-chords.jsonl
g++ -std=c++17 -O3 extend.cpp -lgmpxx -lgmp -o extend
python extend_batch.py pell-grid-2.jsonl > replay-extend.in
./extend < replay-extend.in > replay-extend.out
python mutate.py
python verify.py
```

The mutation script reads the archived grid and chord records and writes mutations.json. The accompanying Lean file is the registered problem statement with its original placeholder.
