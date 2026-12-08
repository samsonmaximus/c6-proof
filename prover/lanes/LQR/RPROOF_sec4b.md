### #0  `1..1../.11.../..11../11..../....1./.....1`  (10 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5) | T(0,1) | `r0_diag_01_hand.json` | `12b6f165b4bb5e5ed3038e1fdb92f693` | 17 / 2 / 34 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,4} {0,5} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(0,4) | `r0_diag_04_hand.json` | `4c993a5c56af56a8a3e0409975e18531` | 17 / 2 / 34 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(0,0); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r0_diag_12_hand.json` | `90ac5076aea42fa9dbca985109d55d53` | 17 / 2 / 34 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {1,5} {2,4} {2,5} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(1,1) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(1,4) | `r0_diag_14_hand.json` | `22ee3292a7a85a6abe5c98050d451283` | 17 / 1 / 17 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {4,5} | D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(5,5) ≥ D(0,0); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2) | T(4,5) | `r0_diag_45_hand.json.gz` | `657611a31247283de0f72a703dd59386` | 219 / 2 / 438 | `p cnf 2086 22392` | 22392 | `cd38d7534dd37f5b00617725212c60a1` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,2} = π{0,1}, π = 021345 with u ↔ v; {0,5} = π{0,4}, π = 012354; {1,5} = π{1,4}, π = 012354; {2,4} = π{1,4}, π = 021345 with u ↔ v; {2,5} = π{1,4}, π = 021354 with u ↔ v.

### #5  `.1.11./.11.../1.1.../1..1../1...1./.....1`  (12 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r5_diag_12_hand.json` | `57342a0338948d863c8a339fb6ed8ecd` | 19 / 2 / 38 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r5_diag_13_hand.json` | `23a62addebab501b2020e0e011b38bd0` | 19 / 1 / 19 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r5_diag_15_hand.json.gz` | `240bb295fb3b0cd4bdb9c9c001a45eb2` | 822 / 2 / 1644 | `p cnf 3214 30464` | 30464 | `1f6607caee3e0b93bdbae2ef4697cf49` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r5_diag_34_hand.json` | `b1a290e8a70190aa314316afa46b0810` | 19 / 2 / 38 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r5_diag_35_hand.json.gz` | `cd081bddd0f391181c4dc91e146024cf` | 187 / 2 / 374 | `p cnf 2352 24044` | 24044 | `36dd4e3b7574eb4a95018aca70c88fcf` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {2,3} = π{1,3}, π = 021345 with u ↔ v; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021345 with u ↔ v; {4,5} = π{3,5}, π = 012435.

### #6  `.111../11..../.11.../1..1../....1./.....1`  (11 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r6_diag_12_hand.json` | `cadd0c36e561a1d0934d0b92b026c2f3` | 18 / 2 / 36 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r6_diag_13_hand.json` | `dacece141578ff319dcb5fe998c22452` | 18 / 2 / 36 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r6_diag_14_hand.json` | `7b7b076d02c6fcb1d72ae74a43f79a21` | 18 / 1 / 18 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r6_diag_23_hand.json` | `80385bfc55413953a9ebedee9db3112b` | 18 / 2 / 36 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,4} {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r6_diag_24_hand.json` | `040a4582fba8971fbf4ee456732a40f1` | 18 / 1 / 18 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,4} {3,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r6_diag_34_hand.json` | `25e843460723ad9dce12988b191af3f3` | 18 / 1 / 18 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r6_diag_45_hand.json.gz` | `a8df97e3cb6b1e3e1852ade05ea0393c` | 457 / 1 / 457 | `p cnf 2363 24070` | 24070 | `a21d454ccb829203d8931751f401e1da` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,5} = π{1,4}, π = 012354; {2,5} = π{2,4}, π = 012354; {3,5} = π{3,4}, π = 012354.

### #11  `111.../111.../11.1../...11./..1.1./.....1`  (14 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5) | T(0,1) | `r11_diag_01_hand.json` | `3cbe930435ab99365a3ed49b32d2a87f` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,3} {0,4} {1,3} {1,4} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(0,3) | `r11_diag_03_hand.json` | `a3cae5dc9c892eb297442ca53501ee22` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,5} {1,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4) | T(5,0) + 71 grown nodes (App. A) | `r11_diag_grow_50_out.json.gz` | `1d4358c74f21e600f93e31576b9b7b79` | 2339 / 1 / 2339 | `p cnf 27603 294238` | 294238 | `178e938a985abfe802e91b6e88adb065` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1); D(3,3) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(5,5) | T(3,4) | `r11_diag_34_hand.json` | `4faba6145fbb674f01f237b65b7eee6e` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(5,5) ≥ D(0,0); D(5,5) ≥ D(1,1); D(5,5) ≥ D(4,4) | T(3,5) | `r11_diag_35_hand.json.gz` | `ec6706aed63ec9f20a12d525e233d4dd` | 239 / 2 / 478 | `p cnf 2960 27903` | 27903 | `24cee0b887d49b0c21542259fa8a0424` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,4} = π{0,3}, π = 012435 with u ↔ v; {1,3} = π{0,3}, π = 102345; {1,4} = π{0,3}, π = 102435 with u ↔ v; {1,5} = π{5,0}, π = 102345; {4,5} = π{3,5}, π = 012435 with u ↔ v.

### #14  `1..11./.111../.111../111.../1...1./.....1`  (15 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5) | T(0,1) | `r14_diag_01_hand.json` | `ef3b5ca7b6434cf0859bc1ea4d377e19` | 22 / 2 / 44 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,4} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(0,4) | `r14_diag_04_hand.json` | `b0de3eed2486319b9c89f43eb2a52d91` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,5} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(0,5) | `r14_diag_05_hand.json` | `cafaf776642e041281042c1cb6b5126c` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(0,0); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r14_diag_12_hand.json` | `bcbafbd9630dc2258fb67144ced1c353` | 22 / 2 / 44 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,4} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(1,1) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(1,4) | `r14_diag_14_hand.json` | `afa5ebbb88f09410120160f3e0a64af2` | 22 / 2 / 44 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(5,5) ≥ D(0,0); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(1,5) | `r14_diag_15_hand.json.gz` | `8b09651b424f6a404e977ef5f0268f03` | 317 / 2 / 634 | `p cnf 2698 26207` | 26207 | `139c78ac032a5e359e811a68251523f7` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(5,5) ≥ D(0,0); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2) | T(5,4) + 77 grown nodes (App. A) | `r14_diag_grow_54_out.json.gz` | `17c792dcf543c7e732f474abb4743acb` | 2896 / 2 / 5792 | `p cnf 34248 345105` | 345105 | `0d13a3c813a8b73b75654539c906b809` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,2} = π{0,1}, π = 021345; {2,4} = π{1,4}, π = 021345; {2,5} = π{1,5}, π = 021345.

### #21  `.1.11./111.../1.1.../1..1../1...1./.....1`  (13 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r21_diag_12_hand.json` | `df18138bf5cc719ef0fa72d3c7f247a1` | 20 / 2 / 40 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r21_diag_13_hand.json` | `58bc3d16c250d4bb328cb5751852c817` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r21_diag_15_hand.json` | `9bc2065675e3511fd93ea7f5924579fc` | 20 / 2 / 40 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r21_diag_23_hand.json` | `ed4cbad93134b66e88cafd04aa306dae` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r21_diag_25_hand.json.gz` | `08adca79baa040e4c3651b8a90368527` | 701 / 2 / 1402 | `p cnf 3454 31644` | 31644 | `09cab3eef850805f81aec1d4a3ebceca` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r21_diag_34_hand.json` | `609d4ff550caf207de3f9c7ea00a0ab9` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r21_diag_35_hand.json.gz` | `8bc8a37ba6ea6d0a4651b5a95bc31a7a` | 292 / 1 / 292 | `p cnf 2582 25339` | 25339 | `2ce4c1814c388c27d78d42119f4b9d13` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {2,4} = π{2,3}, π = 012435; {4,5} = π{3,5}, π = 012435.

### #26  `.111.1/111.../111.../...11./1...1./1....1`  (16 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r26_diag_12_hand.json.gz` | `2ca36706eee5dd77effdcbba15349cdf` | 165 / 2 / 330 | `p cnf 2764 26707` | 26707 | `b1f80d28085a58cbdc30761551e659ba` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r26_diag_13_hand.json.gz` | `16a07f7f4d62e86e7fe8411445aedb7a` | 1055 / 1 / 1055 | `p cnf 3808 33722` | 33722 | `7f688b5cef7627995996b9a8128a0f84` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 81 grown nodes (App. A) | `r26_diag_grow_51_out.json` | `8d5f438a0014ce818978465207a67927` | 1316 / 2 / 2632 | `p cnf 31654 337241` | 337241 | `8f691939b83022e5da1434ad37a3bc0f` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r26_diag_34_hand.json.gz` | `75ec2e96309779189419ffcb8d775e29` | 296 / 2 / 592 | `p cnf 3396 30748` | 30748 | `763167a66f146149522a4d78e65c30e3` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r26_diag_35_hand.json.gz` | `824fd819e746948ff760d9a3cd8f5491` | 223 / 2 / 446 | `p cnf 3114 28915` | 28915 | `95f8fadf9bc246a0ef794098e3db6314` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435 with u ↔ v; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{5,1}, π = 021345; {4,5} = π{3,5}, π = 012435 with u ↔ v.

### #28  `..1111/111.../.11.../1..1../1...1./1....1`  (15 cells, |Stab(S)| = 12)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r28_diag_12_hand.json.gz` | `04c878bab710d8a32fdf746a769ba159` | 514 / 6 / 3084 | `p cnf 4116 37296` | 37296 | `962f694033ddcfab04fdbe1e7f6b933b` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r28_diag_13_hand.json.gz` | `0d58fd54ccf6d4369d068a910ddc80a3` | 860 / 2 / 1720 | `p cnf 3818 34263` | 34263 | `9f26a605a7ef9010f8f50b30c6e4d186` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r28_diag_34_hand.json.gz` | `12029de56d6886b61bfec74832cefb39` | 147 / 2 / 294 | `p cnf 2452 24651` | 24651 | `201347bf22a97f737f16059da0ec8c82` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,3} = π{1,3}, π = 021345 with u ↔ v; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{1,3}, π = 021534 with u ↔ v; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #29  `.11.11/111.../111.../1..11./...11./1....1`  (17 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r29_diag_12_hand.json.gz` | `f39ea9ce920c80edf624b33c8f41d823` | 174 / 2 / 348 | `p cnf 2730 26489` | 26489 | `b4a0acc39de2b678ed65ca052f0dac65` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r29_diag_13_hand.json.gz` | `ffb1f48090f22514f599e265ebf979ca` | 957 / 1 / 957 | `p cnf 3911 34218` | 34218 | `d2dacd90581f24b93b4077a317b03193` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 76 grown nodes (App. A) | `r29_diag_grow_51_out.json.gz` | `99c6cb15d384c787f37c468d34d06a9b` | 3110 / 1 / 3110 | `p cnf 29602 317133` | 317133 | `352d8b38cec8130cce997bb06c109896` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r29_diag_34_hand.json.gz` | `805387f892dc159a5002d84152852613` | 221 / 2 / 442 | `p cnf 3476 31057` | 31057 | `da156aa3780dab9dde371e054f78040d` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4) | T(5,3) + 74 grown nodes (App. A) | `r29_diag_grow_53_out.json.gz` | `cd606dcd663b97582afa68da3949d070` | 14807 / 1 / 14807 | `p cnf 37282 371578` | 371578 | `6ead278f8f7b18abe1783608a5900461` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435 with u ↔ v; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{5,1}, π = 021345; {4,5} = π{5,3}, π = 012435 with u ↔ v.

### #30  `.111../111.../1.1.../...11./1...1./.....1`  (13 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r30_diag_12_hand.json` | `ebc05a4121d27108d1b0382dc88b52fa` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r30_diag_13_hand.json` | `adda1b0741bd382de4918187462cf26a` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r30_diag_14_hand.json` | `ab1dca8fab88cf45aab0c28b5bfc3cd2` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r30_diag_15_hand.json.gz` | `ce52c1c1e5bd6ff4fd3258181a4c281e` | 221 / 1 / 221 | `p cnf 2323 23882` | 23882 | `33f1fbe1349ae8df0cbcd08343356b6f` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r30_diag_34_hand.json` | `9ee8be47741d3444a2b882253c01fbed` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r30_diag_35_hand.json.gz` | `b9635752fe81b8770455a71471d97bec` | 337 / 1 / 337 | `p cnf 2714 26344` | 26344 | `90fef7ec8445ad2773b8d3531e128f4e` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,3} = π{1,4}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021435 with u ↔ v; {4,5} = π{3,5}, π = 021435 with u ↔ v.

### #31  `.11..1/11..1./..11../1..1../1...1./1....1`  (14 cells, |Stab(S)| = 1)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r31_diag_12_hand.json` | `51bb40c19530db8c9a3eb517b2d61da0` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r31_diag_13_hand.json` | `735beb7078ef42a5c525067d7437b20a` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r31_diag_14_hand.json.gz` | `4963acf4ede297ff2a924be7cafe0be2` | 266 / 1 / 266 | `p cnf 2465 24923` | 24923 | `1b16d4ce83e7b281070726418116935d` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r31_diag_15_hand.json` | `5c83ebf02833bcefdd49914f48289a7f` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r31_diag_23_hand.json.gz` | `0589a143b5c414bf3b5e386903d1b86f` | 324 / 1 / 324 | `p cnf 2762 26763` | 26763 | `8dbaf2e1988d4d991b58d042a8ff350f` | s UNSATISFIABLE | s VERIFIED |
| {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r31_diag_24_hand.json.gz` | `aeb75f1af7520e4a34516d7dfbb59004` | 1095 / 1 / 1095 | `p cnf 3276 30618` | 30618 | `2424698eaec504d7765d0cf1888d8c45` | s UNSATISFIABLE | s VERIFIED |
| {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r31_diag_25_hand.json.gz` | `78a7882b48cd8530a3f775d124902eeb` | 345 / 1 / 345 | `p cnf 2818 27120` | 27120 | `3340a252141ceae9b4b177e4a97ed21c` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r31_diag_34_hand.json.gz` | `b70e094aa7ec65450d1127a2a75cff90` | 987 / 1 / 987 | `p cnf 3304 30678` | 30678 | `bea74de29b7f488d45f0ba5138cef586` | s UNSATISFIABLE | s VERIFIED |
| {3,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r31_diag_35_hand.json.gz` | `9541188c5f3d20c35dc153f223e7f62d` | 416 / 1 / 416 | `p cnf 2792 27035` | 27035 | `1d3977aa70de307b82d48813342e3b6d` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r31_diag_45_hand.json.gz` | `a8e1179ce85a2a9abdc9057d09c8413d` | 256 / 1 / 256 | `p cnf 2555 25453` | 25453 | `56f60a96d675f684570986bae2d0c6b1` | s UNSATISFIABLE | s VERIFIED |

### #34  `.111../11..1./1.11../1..1../1...1./.....1`  (14 cells, |Stab(S)| = 1)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r34_diag_12_hand.json` | `cca581a1e63675b9b717e66c89b05553` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r34_diag_13_hand.json` | `e4a5beb2ab138353024f7567e04b36c6` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r34_diag_14_hand.json` | `27e46090f7fc39c14629ada54d16d686` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r34_diag_15_hand.json` | `a91716a1dc638c3ae41d82ac03124b53` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r34_diag_23_hand.json` | `03e903b60e7f88c389b457418d6ebbe6` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r34_diag_24_hand.json` | `1b558dd8fd9d2f6ad5cdab0c92a07526` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r34_diag_25_hand.json.gz` | `f8e15d26f78cae60ceb974c12c163e42` | 279 / 1 / 279 | `p cnf 2646 25854` | 25854 | `b572b70c304fc110c85231c476139298` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r34_diag_34_hand.json` | `d69bed10b65daea3d9e8dcbe94a2aeae` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r34_diag_35_hand.json.gz` | `2f0bc5528bbb9c935039fd9883aefc09` | 253 / 1 / 253 | `p cnf 2467 24754` | 24754 | `af067cd279237a84cd57c159b31760f7` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r34_diag_45_hand.json.gz` | `1c712203b7f3957bef91b1687b908aef` | 305 / 1 / 305 | `p cnf 2772 26636` | 26636 | `4c361a3f8c03772414ecf8ee2c768811` | s UNSATISFIABLE | s VERIFIED |

### #36  `.111.1/111.../1.1.../...11./1...1./1....1`  (15 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r36_diag_12_hand.json.gz` | `61965174d3117faaf00e3ae798b61a3c` | 314 / 1 / 314 | `p cnf 2647 26039` | 26039 | `573f2cea263f99a8dc6d14bdd566870b` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r36_diag_13_hand.json.gz` | `84fae6fb56c72b5f231667575627fc01` | 1394 / 1 / 1394 | `p cnf 3634 33041` | 33041 | `daf77c2e9ea5860f266c0cf9937f0f95` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r36_diag_14_hand.json.gz` | `ff192ec21468ed5a950ec224230d8dae` | 1128 / 1 / 1128 | `p cnf 3575 32421` | 32421 | `9f783269f1c1a51e3f3019eb9b050b29` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r36_diag_15_hand.json.gz` | `6d79eb69c9e954a69d21e15f763d2445` | 228 / 1 / 228 | `p cnf 2574 25515` | 25515 | `187b99a77fae21063904bad74846cad0` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r36_diag_34_hand.json.gz` | `48c60d69e03ff71e45f8b111517abdd6` | 420 / 1 / 420 | `p cnf 3110 28923` | 28923 | `a917c8f398b9f75d5a0f98306cc92d4b` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r36_diag_35_hand.json.gz` | `6cda47c909dd8c2bf781e81d7cc398f1` | 459 / 1 / 459 | `p cnf 3181 29388` | 29388 | `368fc90dd2f461857ea086abfad58ab0` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,3} = π{1,4}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021435 with u ↔ v; {4,5} = π{3,5}, π = 021435 with u ↔ v.

### #37  `.111.1/11..1./1.11../1..1../.1..1./1....1`  (16 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r37_diag_12_hand.json` | `f10e4755581fa6ab9f7ec4946ec9635c` | 23 / 1 / 23 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r37_diag_14_hand.json.gz` | `c855966d0068b68c011899f76f440ff4` | 217 / 2 / 434 | `p cnf 3390 30396` | 30396 | `ea4a5b5dd80d06bf06b5b9f1bb3233d8` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r37_diag_15_hand.json` | `d0db074efb31618d05764e917aceeda0` | 23 / 2 / 46 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r37_diag_23_hand.json.gz` | `cda2f6579a7501b63e630103112cd1af` | 273 / 1 / 273 | `p cnf 2929 27498` | 27498 | `6e9d41a95d99a9b7860e3bc4ef054031` | s UNSATISFIABLE | s VERIFIED |
| {2,4} {3,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r37_diag_24_hand.json.gz` | `fffd25d7893c126b64f1ae8e7c66dbac` | 1334 / 1 / 1334 | `p cnf 3883 34283` | 34283 | `cb6a2103f4f9afbd2c89690b0ab64a4e` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {3,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r37_diag_25_hand.json.gz` | `cc084e79a7a385f9ef3b5609f7d35be9` | 114 / 1 / 114 | `p cnf 2186 22881` | 22881 | `187c085307dca99533d67c85c6e6259e` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3) | T(5,4) + 80 grown nodes (App. A) | `r37_diag_grow_54_out.json.gz` | `b5322b2269ff779b83e78c8b3f442e0f` | 6670 / 1 / 6670 | `p cnf 37500 372681` | 372681 | `1eb39a707853577a85c3141fb7a09bcf` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{1,2}, π = 013245 with u ↔ v; {3,4} = π{2,4}, π = 013245 with u ↔ v; {3,5} = π{2,5}, π = 013245 with u ↔ v.

### #38  `..1111/11.1../1.1.1./.1.1../1...1./1....1`  (16 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {3,4} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r38_diag_12_hand.json.gz` | `d1cc16046ad0ea190e2bf3b03032e881` | 1000 / 1 / 1000 | `p cnf 3709 33073` | 33073 | `850283f03ac7d3d97399030b950525a8` | s UNSATISFIABLE | s VERIFIED |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r38_diag_13_hand.json.gz` | `16c8d1639bb23f4de139e44f32cc5615` | 389 / 1 / 389 | `p cnf 3266 29804` | 29804 | `392947dbdcf6ac4ce0c96aff885e66fe` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r38_diag_14_hand.json.gz` | `885b81b1faab65ae009e09a7c1cc82e0` | 915 / 1 / 915 | `p cnf 3673 32772` | 32772 | `ed8e522abd6af65b2afb644c92d2710b` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {3,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 80 grown nodes (App. A) | `r38_diag_grow_51_out.json.gz` | `54c7043f7ce0fa9c22155c5266031413` | 16981 / 1 / 16981 | `p cnf 42687 416202` | 416202 | `98344cb820bffe18763181d5540e79a5` | s UNSATISFIABLE | s VERIFIED |
| {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r38_diag_24_hand.json.gz` | `ebe5ee4e7ad83bcd4c95304b63715adf` | 323 / 1 / 323 | `p cnf 2713 26420` | 26420 | `77e4e395d7d1eff80ef27cb1ea9d2c5a` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {4,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r38_diag_25_hand.json.gz` | `ea3f30e5c33ddc441bb885bf9e68447d` | 187 / 1 / 187 | `p cnf 2563 25384` | 25384 | `3201d4d48051ac3c5abd2230bfde5c97` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {3,4} = π{1,2}, π = 034125 with u ↔ v; {2,3} = π{1,4}, π = 034125 with u ↔ v; {3,5} = π{5,1}, π = 034125 with u ↔ v; {4,5} = π{2,5}, π = 034125 with u ↔ v.

### #39  `.11..1/11..1./1.11../1..1../1...1./1....1`  (15 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r39_diag_12_hand.json` | `4d24a6ccaf36036b945f876877d39131` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r39_diag_13_hand.json` | `98e68169c904c5bd351195876ba444d9` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r39_diag_14_hand.json.gz` | `54c6ac9f3f8955aec32c717b9233b141` | 254 / 1 / 254 | `p cnf 2828 27065` | 27065 | `6cd88c5b77476a49a6c09dab6dc4cc3f` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r39_diag_15_hand.json` | `81e8f6eef65ee52206151a4833a67f93` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r39_diag_34_hand.json.gz` | `2362e665b58cf582c0524be2e37e849e` | 1253 / 1 / 1253 | `p cnf 3643 32954` | 32954 | `6a2b5c48fa6a075a67a279ca8df7ac5b` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r39_diag_35_hand.json.gz` | `54bef68f46b4e0aa53c1d0dc6e41c781` | 260 / 1 / 260 | `p cnf 2691 26249` | 26249 | `db37edb9190876db66c7e9308bb4fcfb` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {2,4} = π{1,3}, π = 021435; {2,3} = π{1,4}, π = 021435; {2,5} = π{1,5}, π = 021435; {4,5} = π{3,5}, π = 021435.

### #41  `.111.1/11..1./1.1.../..11../1...1./1....1`  (15 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r41_diag_12_hand.json` | `d078cc0a7a91dd782fceb6735b2b79fc` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r41_diag_13_hand.json` | `ed27966a49ceea014fee636dc4300360` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r41_diag_14_hand.json.gz` | `657748f8139dc892b84b466d1148b756` | 277 / 1 / 277 | `p cnf 2889 27454` | 27454 | `91bb33bd9f319b12bacc982f4e2eb555` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r41_diag_15_hand.json` | `4de203dd47a696cf49c3356b3283c4a1` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r41_diag_34_hand.json.gz` | `2301b0bf2b8331bb9bef449c17bfec20` | 1334 / 1 / 1334 | `p cnf 3605 32807` | 32807 | `61d475cc1bba878c8235a413baaeb20c` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r41_diag_35_hand.json.gz` | `73114efed7ef6b359b68a8c303b17588` | 265 / 1 / 265 | `p cnf 2729 26482` | 26482 | `b1a35927d206c55f879e0fc7e0c2a12a` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,3} = π{1,4}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021435 with u ↔ v; {4,5} = π{3,5}, π = 021435 with u ↔ v.

### #42  `.111.1/111.../111.../1..11./1...1./1....1`  (17 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r42_diag_12_hand.json.gz` | `f57f6db0a7cf2b029949ab55b27f3fd8` | 332 / 1 / 332 | `p cnf 3137 28949` | 28949 | `ec70022079ef1654ff558dda7de0e044` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r42_diag_13_hand.json` | `728cefe43955d2446a1c4a8463df70a7` | 24 / 1 / 24 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r42_diag_14_hand.json.gz` | `1885dc4430189a70963cc1ad7d0e5d4d` | 1227 / 1 / 1227 | `p cnf 4017 35124` | 35124 | `07a3edd5e7d8f674d5ca9964a3104a3f` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 86 grown nodes (App. A) | `r42_diag_grow_51_out.json.gz` | `479f08f5219ce5de372efe54d8a2cd45` | 6826 / 1 / 6826 | `p cnf 40093 400455` | 400455 | `660aba664e70bdbdd5fb2771fdf57246` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r42_diag_34_hand.json.gz` | `29072b0b0d265722439a13882873fafa` | 204 / 2 / 408 | `p cnf 3304 29989` | 29989 | `423d31fe0cf610a0a19dcdcbbd5f0527` | s UNSATISFIABLE | s VERIFIED |
| {3,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r42_diag_35_hand.json` | `3043e49707893dc64a75018a0d997576` | 24 / 2 / 48 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r42_diag_45_hand.json.gz` | `513501786e0e13f671a166ebbadc8323` | 154 / 2 / 308 | `p cnf 3112 28739` | 28739 | `c868027fe05424007841c98a81a27795` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {2,3} = π{1,3}, π = 021345; {2,4} = π{1,4}, π = 021345; {2,5} = π{5,1}, π = 021345.

### #43  `.11111/111.../.11.../1..1../1...1./1....1`  (16 cells, |Stab(S)| = 6)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r43_diag_12_hand.json.gz` | `2dcb19d622b89353d3ae44e2be73d576` | 510 / 6 / 3060 | `p cnf 4278 38223` | 38223 | `6f99e776becf7d7b27d934553d5a2219` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r43_diag_13_hand.json` | `f0eb751ea6154c66c85577a93d51e6d7` | 23 / 2 / 46 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} {2,4} {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r43_diag_23_hand.json.gz` | `f02c54dca1dc36174892e1627492c878` | 806 / 2 / 1612 | `p cnf 4056 35566` | 35566 | `ad19751ed036a5706cf09695ed57ee94` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r43_diag_34_hand.json.gz` | `e3b2c23d0cd92257112439c17019e86f` | 332 / 1 / 332 | `p cnf 3051 28289` | 28289 | `6b09cfd4e6b537148797a011ca24afb5` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,4} = π{2,3}, π = 012435; {2,5} = π{2,3}, π = 012534; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #44  `.11111/11..1./1.11../1.11../.1..1./1....1`  (18 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r44_diag_12_hand.json` | `a20ac38b6396ac88f3f2902b613b11ff` | 25 / 1 / 25 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r44_diag_14_hand.json.gz` | `b8f5798fe56621d33d1902353dadf429` | 224 / 2 / 448 | `p cnf 3272 29811` | 29811 | `083eecafdf480c78adce90a34b121d9d` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r44_diag_15_hand.json` | `a4054fa50db2a089139f48b1d302ca1a` | 25 / 2 / 50 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r44_diag_23_hand.json.gz` | `022417ed1c5323ad6b0edd01d1dc6515` | 387 / 1 / 387 | `p cnf 3288 29886` | 29886 | `058c0ff0f2043e61edefb88eded5ed0e` | s UNSATISFIABLE | s VERIFIED |
| {2,4} {3,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r44_diag_24_hand.json.gz` | `f95edcb5ab6cedbada78e7afc9c064bb` | 1164 / 1 / 1164 | `p cnf 4218 36243` | 36243 | `fb487676028421b6238642774000cb9d` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {3,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4) | T(5,2) + 78 grown nodes (App. A) | `r44_diag_grow_52_out.json.gz` | `263388a3b1bef1383b9e3140a0bca186` | 5639 / 1 / 5639 | `p cnf 35996 361334` | 361334 | `84583c62ebbdf54df39366a502595265` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3) | T(5,4) + 77 grown nodes (App. A) | `r44_diag_grow_54_out.json.gz` | `ab39d1e8a4621fa6891465621ab9e108` | 9211 / 1 / 9211 | `p cnf 38356 377400` | 377400 | `6bd68c98a98276cfe016c54951c085ed` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{1,2}, π = 013245; {3,4} = π{2,4}, π = 013245; {3,5} = π{5,2}, π = 013245.
