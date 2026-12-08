### #1  `1..1../.11.../.11.../1..1../.....1/....1.`  (10 cells, |Stab(S)| = 32)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} {1,3} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3) | T(1,0) + 51 grown nodes (App. A) | `r1_diag_grow_10_out.json.gz` | `50e4f526aee52cda876354414cbb8d30` | 7098 / 2 / 14196 | `p cnf 22227 229323` | 229323 | `8ac08ac0565173694779ebbc86261b90` | s UNSATISFIABLE | s VERIFIED |
| {0,3} {1,2} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2) | T(3,0) + 44 grown nodes (App. A) | `r1_diag_grow_30_out.json.gz` | `e7d3dcac1914e1f132f3d89cd7cda760` | 4300 / 2 / 8600 | `p cnf 17202 183874` | 183874 | `af1ae1ce1c637c4901703fe5dc9f4c9a` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,2} = π{1,0}, π = 021345; {1,3} = π{1,0}, π = 130245; {2,3} = π{1,0}, π = 230145; {1,2} = π{3,0}, π = 103245.

### #2  `1....1/.1.1../..1.1./...1.1/..1.1./11....`  (12 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,3} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(0,1) | `r2_diag_01_hand.json.gz` | `0cbb0cc02c39a61972881c7fc95f7e6c` | 1235 / 2 / 2470 | `p cnf 2786 28709` | 28709 | `0766ebd90c7c0bdd4a8ac8bcdce7f918` | s UNSATISFIABLE | s VERIFIED |
| {0,2} {0,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4) | T(2,0) + 64 grown nodes (App. A) | `r2_diag_grow_20_out.json.gz` | `b89238eee861d95b4c19fb20a2bd68ab` | 19318 / 1 / 19318 | `p cnf 32239 325883` | 325883 | `04e298cba44b8164e3366f31cffd6f50` | s UNSATISFIABLE | s VERIFIED |
| {1,2} {1,4} {2,3} {3,4} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4) | T(1,2) | `r2_diag_12_hand.json.gz` | `1ef8b665860befe7e30ce0f0dbe7f4a1` | 3796 / 1 / 3796 | `p cnf 3083 31873` | 31873 | `9c48fa9e405d3a47c418a4287ab7270e` | s UNSATISFIABLE | s VERIFIED |
| {1,3} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(3,3) ≥ D(0,0); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4) | T(1,3) | `r2_diag_13_hand.json.gz` | `56206a18b8a14e61fbf8650e12e937f3` | 551 / 2 / 1102 | `p cnf 2560 26004` | 26004 | `8d4dcbe489e1305f18d569b0f27fedef` | s UNSATISFIABLE | s VERIFIED |
| {2,4} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3) | T(2,4) | `r2_diag_24_hand.json.gz` | `75fb5b63876f400fe01a3a44fae5ac0a` | 318 / 2 / 636 | `p cnf 2552 25503` | 25503 | `1fee27e577c6b0b4f9e902704416f20c` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,3} = π{0,1}, π = 032145 with u ↔ v; {0,4} = π{2,0}, π = 014325; {1,4} = π{1,2}, π = 014325; {2,3} = π{1,2}, π = 032145 with u ↔ v; {3,4} = π{1,2}, π = 034125 with u ↔ v.

### #7  `.1..11/11..../..11../..11../.1..1./1....1`  (13 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r7_diag_12_hand.json` | `5697888d36a893c6781b1fa956c8b52d` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5) | T(4,1) | `r7_diag_41_hand.json.gz` | `64c81c44a535850285e23c6e6b7b52ac` | 344 / 2 / 688 | `p cnf 2740 26645` | 26645 | `322f04c386d0a4c4e0fcfeff62cbd3d3` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r7_diag_15_hand.json` | `95082717ff78bc6d4ad756311ddda8c0` | 20 / 2 / 40 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r7_diag_23_hand.json.gz` | `740f2e5e69fe97b8df647efeafed6017` | 395 / 1 / 395 | `p cnf 2794 26714` | 26714 | `38a352a64aa50c94b4baae1989eb794e` | s UNSATISFIABLE | s VERIFIED |
| {2,4} {3,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r7_diag_24_hand.json.gz` | `c3847512c64d9dbb7bc074cc41560f41` | 3589 / 1 / 3589 | `p cnf 3520 34264` | 34264 | `e0ac286b8c1e564fc189b4e781a1c3b7` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {3,5}, half 04 ≤ 44 (§2e) | D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(4,4) ≥ D(0,4) | T(5,2) | `r7_diag_grow_52_out_04le44.json.gz` | `683a252d4a8acd0888f55203fbc5fbdd` | 3916 / 1 / 3916 | `p cnf 3559 34825` | 34825 | `46c96bae00387c6a8ce0307304186e39` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {3,5}, half 44 ≤ 04 (§2e) | D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(0,4) ≥ D(4,4) | T(5,2) + 69 grown nodes (App. A) | `r7_diag_grow_52_out_44le04.json.gz` | `7a7d07226e9487092a49087b400d8020` | 37169 / 1 / 37169 | `p cnf 39602 395978` | 395978 | `c17bc74577718a782397033e1f841aa9` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r7_diag_45_hand.json.gz` | `1de2c74a9c6449fbdca5ed0a2eb07ab1` | 1335 / 2 / 2670 | `p cnf 3132 30942` | 30942 | `6938881320b102112d0377b53ffefb27` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{1,2}, π = 013245; {3,4} = π{2,4}, π = 013245; {3,5} = π{5,2}, π = 013245.

### #9  `111.../111.../11.1../..11../....1./.....1`  (13 cells, |Stab(S)| = 8)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5) | T(0,1) | `r9_diag_01_hand.json` | `168eaecbdc35f1e3638c8c2828b7fd21` | 20 / 4 / 80 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,3} {1,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(0,3) | `r9_diag_03_hand.json` | `ddbaffc1b05c50d99e0aee61ab711556` | 20 / 4 / 80 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,4} {0,5} {1,4} {1,5} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(0,0) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(0,4) | `r9_diag_04_hand.json` | `869b4c4490ad89f135ebbb47dce0ba0a` | 20 / 2 / 40 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,4} {3,5} | D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1); D(3,3) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(5,5) | T(3,4) | `r9_diag_34_hand.json` | `b61682f67697b6e7f34b287272a5d37f` | 20 / 4 / 80 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {4,5} | D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(5,5) ≥ D(0,0); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3) | T(4,5) | `r9_diag_45_hand.json.gz` | `d30f8ede8570a160161ec5ce42116e48` | 194 / 4 / 776 | `p cnf 2884 27280` | 27280 | `fdadc504f5b4a4bf31b76ef0ce8213ab` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{0,3}, π = 102345; {0,5} = π{0,4}, π = 012354; {1,4} = π{0,4}, π = 102345; {1,5} = π{0,4}, π = 102354; {3,5} = π{3,4}, π = 012354.

### #12  `11.1../111.../.11.../1..1../.....1/....1.`  (12 cells, |Stab(S)| = 8)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) | `r12_diag_01_hand.json` | `afd1c70754736432572e1d3c54da01d8` | 19 / 4 / 76 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,2} {1,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3) | T(0,2) | `r12_diag_02_hand.json` | `787b6e8f402a59436b48504206126fad` | 19 / 4 / 76 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,3} {1,2} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2) | T(3,0) + 62 grown nodes (App. A) | `r12_diag_grow_30_out.json.gz` | `5e8baec8b98dec979769deed9592bc27` | 10802 / 2 / 21604 | `p cnf 27921 289096` | 289096 | `7a0c96e24710a26bdafbcfd4f1fcc540` | s UNSATISFIABLE | s VERIFIED |
| {2,3} | D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1); D(2,2) ≥ D(0,0); D(2,2) ≥ D(1,1) | T(3,2) + 114 grown nodes (App. A) | `r12_diag_grow_32_out.json.gz` | `09ad0a277c887293f15080004661e0b4` | 28122 / 1 / 28122 | `p cnf 47193 496031` | 496031 | `f365033b7ce511c5fe76db4e9e8c42cd` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{0,2}, π = 103245; {1,2} = π{3,0}, π = 103245.

### #13  `.11..1/.1..1./..11../1..1../1...1./1....1`  (13 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {3,4} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r13_diag_12_hand.json.gz` | `0408c9eb4ad4f32f20b4e3a4e6510c05` | 1196 / 1 / 1196 | `p cnf 3056 29423` | 29423 | `b494b52d92e9fbd26087059333d6f9a9` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r13_diag_13_hand.json.gz` | `ab5ca166a9edb2fa4fbf8caa752d73b5` | 1237 / 1 / 1237 | `p cnf 3064 29512` | 29512 | `e76e55be97382a32791f5b9b3ff010f3` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r13_diag_14_hand.json.gz` | `79ca6de93900f5ead6cd440d3b582b18` | 409 / 1 / 409 | `p cnf 2550 25600` | 25600 | `a796aee67ab0a93e6e495793eae4c06f` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} {3,5} {4,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r13_diag_15_hand.json.gz` | `566a2c3cecb6cb50f4430d439f4009e3` | 423 / 1 / 423 | `p cnf 2623 26052` | 26052 | `0fa72096a334d403cb81a3a2aac12252` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {3,4} = π{1,2}, π = 034125 with u ↔ v; {2,4} = π{1,3}, π = 021435; {2,3} = π{1,4}, π = 021435; {2,5} = π{1,5}, π = 021435; {3,5} = π{1,5}, π = 034125 with u ↔ v; {4,5} = π{1,5}, π = 043215 with u ↔ v.

### #15  `.1..11/1.11../.11.../.1.1../1...1./1....1`  (14 cells, |Stab(S)| = 16)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {2,3} {4,5} | D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r15_diag_23_hand.json.gz` | `af2d42bad993228e648556be9ad84591` | 191 / 4 / 764 | `p cnf 1278 11371` | 11371 | `4758834c9a4af341054646f6586bc4b2` | s UNSATISFIABLE | s VERIFIED |
| {2,4} {2,5} {3,4} {3,5} | D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r15_diag_24_hand.json.gz` | `a4632a6e521c24079e09c67f95da5819` | 179 / 2 / 358 | `p cnf 1131 10164` | 10164 | `276734502d20cfadabbdfb65f3665214` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {4,5} = π{2,3}, π = 104523; {2,5} = π{2,4}, π = 012354; {3,4} = π{2,4}, π = 013245; {3,5} = π{2,4}, π = 013254.

### #16  `11.1../11..../1..1../..1.../.....1/....1.`  (10 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} | none | T(1,0) + 52 grown nodes (App. A) | `r16_diag_grow_10_out.json.gz` | `e43e02ab6d50240fd0e5523df6a1bb2d` | 8739 / 1 / 8739 | `p cnf 20091 213340` | 213340 | `8b81da939d7c539c74100303764a2473` | s UNSATISFIABLE | s VERIFIED |

### #17  `.111../11..../1..1../1.1.../.....1/....1.`  (11 cells, |Stab(S)| = 8)

One instance without hypotheses (§2d); no cover and no symmetry is used.

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| all D | none | p covers a (1,1)-row in colour 0 + 49 grown nodes (App. A) | `r17_g1_110_free_out.json.gz` | `9741d215ca90a2fa9648ded8fd6b2555` | 4404 / 1 / 4404 | `p cnf 17414 188065` | 188065 | `29d2e9fe21c8b80d411c963d26396b2b` | s UNSATISFIABLE | s VERIFIED |

### #18  `.111../111.../1.1.../1..1../....1./.....1`  (12 cells, |Stab(S)| = 4)

Cover: scheme **sum** (§2b), regions = orbits of unordered pairs of colours ≠ 0 under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | contradictory: s_1 <= s_4 = 0 | none needed: the region is empty because D ≥ 1 on S | | | | | | | | |
| {1,3} {2,3} | contradictory: s_1 <= s_4 = 0 | none needed: the region is empty because D ≥ 1 on S | | | | | | | | |
| {1,4} {1,5} {2,4} {2,5} | contradictory: s_1 <= s_5 = 0 | none needed: the region is empty because D ≥ 1 on S | | | | | | | | |
| {3,4} {3,5} | contradictory: s_3 <= s_5 = 0 | none needed: the region is empty because D ≥ 1 on S | | | | | | | | |
| {4,5} | none | T(4,5) | `r18_sum_45_hand.json.gz` | `118fd0f9fb3dd061a9f1518f91e5d542` | 217 / 2 / 434 | `p cnf 2678 25889` | 25889 | `b1e5dfd2973a679f46e3f68d920263da` | s UNSATISFIABLE | s VERIFIED |

### #20  `11..1./1.11../.111../.1.1../1...1./.....1`  (14 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,2} {0,3} | D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(0,2) | `r20_diag_02_hand.json` | `51db7bdcf68c7bddf3b2b8568b367378` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,4} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(0,4) | `r20_diag_04_hand.json` | `300ea826ea429432ef49a17753100fe9` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,5} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(0,5) | `r20_diag_05_hand.json` | `b9754d03bfcb8a7bdafa342e075dc5d6` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {2,3} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(0,0); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r20_diag_23_hand.json` | `f20680658e68a578f0d2662353a8553d` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,4} {3,4} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r20_diag_24_hand.json` | `962885167687100d539eb42ffe98b0e3` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,5} {3,5} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(0,0); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r20_diag_25_hand.json.gz` | `0ff6a1a3254368d3b597befa9e9cbda0` | 311 / 1 / 311 | `p cnf 2664 25826` | 25826 | `8060ca5f364e57b6f77d895d1ab46368` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(5,5) ≥ D(0,0); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(4,4) ≥ D(0,0); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3) | T(5,4) + 74 grown nodes (App. A) | `r20_diag_grow_54_out.json.gz` | `689233ab582bde5cf87cb7d217c22676` | 5417 / 1 / 5417 | `p cnf 33636 336496` | 336496 | `2299c2ba192bd37ef1b14ec209a6050c` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,3} = π{0,2}, π = 013245 with u ↔ v; {3,4} = π{2,4}, π = 013245 with u ↔ v; {3,5} = π{2,5}, π = 013245 with u ↔ v.

### #23  `.1.111/.11.../1.1.../1..1../1...1./1....1`  (14 cells, |Stab(S)| = 12)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r23_diag_12_hand.json.gz` | `d5c103b2e05e67a8a015ba17ab04e804` | 582 / 6 / 3492 | `p cnf 3846 36101` | 36101 | `c822bcb25f260649c0dc78393a7e179b` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r23_diag_13_hand.json.gz` | `cdb49240fb3782e6257f2a658e5e1c9b` | 778 / 2 / 1556 | `p cnf 3460 31974` | 31974 | `ced4a586d805168d41aff02d551d49ba` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r23_diag_34_hand.json.gz` | `26f728f91037cc3372ba60df0d826112` | 132 / 2 / 264 | `p cnf 2362 24111` | 24111 | `a474e9422e08244f8b19523c3b7fd5a4` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,3} = π{1,3}, π = 021345 with u ↔ v; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{1,3}, π = 021534 with u ↔ v; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #24  `.1.111/111.../.11.../1..1../1...1./1....1`  (15 cells, |Stab(S)| = 12)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r24_diag_12_hand.json.gz` | `0d5cf86b3e37418f395edf4b31643d7d` | 1098 / 12 / 13176 | `p cnf 4182 47153` | 47153 | `d3ea5fddf8b2f6656d7187cd0ba33f61` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r24_diag_13_hand.json` | `1b086f698936526bf2db132adadc48fb` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} {2,4} {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r24_diag_23_hand.json.gz` | `f774009ae74203578d8b1442ee212e5b` | 517 / 4 / 2068 | `p cnf 3736 33736` | 33736 | `efde896da652e88fe206faebe2a10123` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r24_diag_34_hand.json.gz` | `eaa6dd79fda5708b70008901296f70f2` | 251 / 2 / 502 | `p cnf 3016 28030` | 28030 | `8aa7ed6b8edb69bd4cce026c32cc6399` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,4} = π{2,3}, π = 012435; {2,5} = π{2,3}, π = 012534; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #25  `.1111./111.../111.../1..1../1...1./.....1`  (15 cells, |Stab(S)| = 8)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r25_diag_12_hand.json` | `db9992533782c8e08e5f6adfc1866ac2` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r25_diag_13_hand.json` | `4f4fae29d651b925aeff09c24e62474c` | 22 / 2 / 44 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r25_diag_15_hand.json.gz` | `5e2775e5a391439c90d82993a7c243db` | 981 / 4 / 3924 | `p cnf 4062 37435` | 37435 | `b4feddc83a0d94ac68e976a4122f2e96` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r25_diag_34_hand.json` | `f9b03b558d876dab4c6a3253bdd55b03` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r25_diag_35_hand.json.gz` | `2319d4edfcae64adb4d8fcc244deeb9c` | 202 / 4 / 808 | `p cnf 3160 29066` | 29066 | `a4ff6126da86f5e63462dd8587cad45a` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435; {2,5} = π{1,5}, π = 021345; {4,5} = π{3,5}, π = 012435.

### #27  `.111.1/11..1./1.11../1.11../.1..1./1....1`  (17 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r27_diag_12_hand.json` | `a60c173f3b9be06de1f96fc29b088376` | 24 / 2 / 48 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r27_diag_14_hand.json.gz` | `3b6835fd63c9f38739cc6d07b4d6e609` | 181 / 4 / 724 | `p cnf 3520 31283` | 31283 | `8f06b27f8ff16d342ce400360f808eac` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r27_diag_15_hand.json` | `a6c3279b49c1924ff459d40b179a4012` | 24 / 4 / 96 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r27_diag_23_hand.json.gz` | `305177957665d2f2163624110666749f` | 154 / 2 / 308 | `p cnf 2679 25936` | 25936 | `37379f411ab0276daec69428093ce13b` | s UNSATISFIABLE | s VERIFIED |
| {2,4} {3,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r27_diag_24_hand.json.gz` | `100195382255c278bc9d7d88cf2a5092` | 789 / 2 / 1578 | `p cnf 4066 35425` | 35425 | `16af99d0904214f62c755f8d1b348ebd` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {3,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r27_diag_25_hand.json.gz` | `71bef053d1d02bf1515c16dc14205e55` | 107 / 2 / 214 | `p cnf 2498 24788` | 24788 | `ffb44df9674f7dd5f3acf31236d45f64` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3) | T(5,4) + 75 grown nodes (App. A) | `r27_diag_grow_54_out.json.gz` | `7d7bc8921b32d7e904b14270a96a1f13` | 2598 / 2 / 5196 | `p cnf 34645 345540` | 345540 | `bae911566c28ce542f0019c87d89ba26` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{1,2}, π = 013245; {3,4} = π{2,4}, π = 013245; {3,5} = π{2,5}, π = 013245.

### #32  `11..11/1.11../.11.../.1.1../1...1./1....1`  (15 cells, |Stab(S)| = 8)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,2} {0,3} | D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(0,2) | `r32_diag_02_hand.json` | `08d86374d8e793a5ab806a3255147f13` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {0,4} {0,5} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(0,4) | `r32_diag_04_hand.json` | `1193d180f7929995c10f04a571f5a0e9` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(0,0); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r32_diag_23_hand.json` | `0117095f18b9c7269c3cafbef17e5792` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,4} {2,5} {3,4} {3,5} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r32_diag_24_hand.json.gz` | `0cb384057880e0a55b1274c75b4caba8` | 208 / 2 / 416 | `p cnf 2708 26108` | 26108 | `457bbe51b377116ecda0933e243f81e8` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(0,0); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(0,0); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r32_diag_45_hand.json.gz` | `25d857398b670a23d09263b4060b75ef` | 631 / 4 / 2524 | `p cnf 4050 36109` | 36109 | `fe4b4d5077442963597c6327b42187ee` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,3} = π{0,2}, π = 013245; {0,5} = π{0,4}, π = 012354; {2,5} = π{2,4}, π = 012354; {3,4} = π{2,4}, π = 013245; {3,5} = π{2,4}, π = 013254.

### #33  `1111../11..../1..1../1.1.../.....1/....1.`  (12 cells, |Stab(S)| = 8)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} | none | T(1,0) + 55 grown nodes (App. A) | `r33_diag_grow_10_out.json.gz` | `f949127a608f9d2f7edc153a4ba65879` | 8117 / 1 / 8117 | `p cnf 21719 227292` | 227292 | `73cb94e0c7b3695e06bff8a55cce3ca6` | s UNSATISFIABLE | s VERIFIED |

### #35  `.1111./111.../1.1.../1..1../1...1./.....1`  (14 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r35_diag_12_hand.json` | `ceaea3af7434e9012da4bb5bcb064ee5` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r35_diag_13_hand.json` | `3988f5421c34880a0c0c0a70dddcca9b` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r35_diag_15_hand.json.gz` | `070f8bac2f3baedec775738d4114eb14` | 1266 / 2 / 2532 | `p cnf 3864 35210` | 35210 | `68fe089720c61d67d7e9226705ec7f12` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r35_diag_34_hand.json` | `9b95ac4af06f1fd64501632a4b00cab2` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r35_diag_35_hand.json.gz` | `c0d72b26beb499bc27fa0281aa1614c5` | 232 / 2 / 464 | `p cnf 3102 28585` | 28585 | `cf04aa764e41d0be528a34f8d4a04045` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {2,3} = π{1,3}, π = 021345 with u ↔ v; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021345 with u ↔ v; {4,5} = π{3,5}, π = 012435.

### #40  `.1.111/111.../1.1.../1..1../1...1./1....1`  (15 cells, |Stab(S)| = 6)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r40_diag_12_hand.json.gz` | `a6f3c94a63fca27ae86cf0d7f1355457` | 553 / 6 / 3318 | `p cnf 4110 37481` | 37481 | `0ab67f3b4b466096cae72387e7725333` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r40_diag_13_hand.json` | `57b4f7558379edc33e7f2df02df4f0c6` | 22 / 2 / 44 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} {2,4} {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r40_diag_23_hand.json.gz` | `8691862539d81cf7e70bf0c3b7cd00fd` | 876 / 2 / 1752 | `p cnf 3948 35070` | 35070 | `52979ae22729046e96bb03c4e3ac7df0` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r40_diag_34_hand.json.gz` | `1dfd709e3c88e5e42a5726e17d953c31` | 319 / 1 / 319 | `p cnf 2979 27868` | 27868 | `e30687d75b67145e6ba2cae9549641eb` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,4} = π{2,3}, π = 012435; {2,5} = π{2,3}, π = 012534; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #46  `.11111/111.../111.../1..1../1...1./1....1`  (17 cells, |Stab(S)| = 24)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r46_diag_12_hand.json.gz` | `5fc320d5e67029e521a9aa49bf11c746` | 423 / 12 / 5076 | `p cnf 4632 41880` | 41880 | `530629e688fe0ef89cc04643270ba900` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r46_diag_13_hand.json.gz` | `6fbe47e132693603123f76d55a4be8fa` | 945 / 4 / 3780 | `p cnf 4388 39427` | 39427 | `79cac547082b21283cbcd13270ce4dbf` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r46_diag_34_hand.json.gz` | `5cfce883e7a9d5f66f6b512b3daf6c8b` | 211 / 4 / 844 | `p cnf 3482 31154` | 31154 | `971e6dc2c09137a71d75bf9e0f4fb188` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435; {2,5} = π{1,3}, π = 021534; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #47  `.11111/11..1./1.11../1.11../11..1./1....1`  (19 cells, |Stab(S)| = 16)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} {2,4} {3,4} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r47_diag_12_hand.json.gz` | `4158ca17c3abef8af562f1b2d8b68d94` | 822 / 2 / 1644 | `p cnf 4460 37977` | 37977 | `573e53ea8703c6f7186839da593b904e` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r47_diag_14_hand.json.gz` | `d8707b3f18100990d8e8480104f1be6a` | 195 / 4 / 780 | `p cnf 3374 30560` | 30560 | `280f9ce8502468017cfb0cc7a2dda240` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} {3,5} {4,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 80 grown nodes (App. A) | `r47_diag_grow_51_out.json.gz` | `557339fc08d1d373b889d4aa076dd35f` | 18717 / 1 / 18717 | `p cnf 43671 423770` | 423770 | `e2628aef33c57da8ff8364111aee89a6` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{1,2}, π = 013245; {2,4} = π{1,2}, π = 024135; {3,4} = π{1,2}, π = 034125; {2,3} = π{1,4}, π = 021435; {2,5} = π{5,1}, π = 021435; {3,5} = π{5,1}, π = 031425; {4,5} = π{5,1}, π = 042315.

### #48  `.1111./11..1./1.11../1..1../1...1./.....1`  (15 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {3,4} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r48_diag_12_hand.json` | `78102adb06da21c641233e44ff6f41eb` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r48_diag_13_hand.json` | `1c68f4bfd6e3a2fc53f4db71272c5411` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r48_diag_14_hand.json` | `c9fbd5eb89e1c40f15eeaaa0fd5f5f73` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} {3,5} {4,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r48_diag_15_hand.json.gz` | `dc513a8581824f26026c8fce8d048603` | 307 / 1 / 307 | `p cnf 2958 27730` | 27730 | `f33530417edc9189424cafeb3e0ce782` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {3,4} = π{1,2}, π = 034125 with u ↔ v; {2,4} = π{1,3}, π = 021435; {2,3} = π{1,4}, π = 021435; {2,5} = π{1,5}, π = 021435; {3,5} = π{1,5}, π = 034125 with u ↔ v; {4,5} = π{1,5}, π = 043215 with u ↔ v.

### #49  `.111.1/11..1./1.11../1..1../1...1./1....1`  (16 cells, |Stab(S)| = 1)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r49_diag_12_hand.json` | `7e7b750d08b6f24b4e07d4409b6fce0e` | 23 / 1 / 23 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r49_diag_13_hand.json` | `edbf2074a862c46cc30e33fc4f7711d0` | 23 / 1 / 23 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r49_diag_14_hand.json.gz` | `d50406a813c38e0e56e96215a6eeef6a` | 337 / 1 / 337 | `p cnf 3115 28846` | 28846 | `67bff2f9a4cfab3fd9d356695e145834` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r49_diag_15_hand.json` | `3954ea2164296fb789105e73a714c7b7` | 23 / 1 / 23 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r49_diag_23_hand.json.gz` | `270d67a90d50e8e7f30efa33d1e97fe7` | 330 / 1 / 330 | `p cnf 2999 28143` | 28143 | `3740f0be00f7db25baef8c84fb919cd2` | s UNSATISFIABLE | s VERIFIED |
| {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r49_diag_24_hand.json.gz` | `dac2f1fea1a53f072afbbb2bce78826a` | 1338 / 1 / 1338 | `p cnf 3855 34287` | 34287 | `16533c038ccd86dfac83573c95c07c9c` | s UNSATISFIABLE | s VERIFIED |
| {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r49_diag_25_hand.json.gz` | `34efbc7753576f11ecd9fa692317edd2` | 275 / 1 / 275 | `p cnf 2919 27608` | 27608 | `5b5f37d318200dea1cb493d115c41faf` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r49_diag_34_hand.json.gz` | `f726443e5fdb84d95ff9c2a581ed5f99` | 1352 / 1 / 1352 | `p cnf 3853 34289` | 34289 | `d2d90fca69145a8f30f9fba8d50515ce` | s UNSATISFIABLE | s VERIFIED |
| {3,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r49_diag_35_hand.json.gz` | `f3a228eb0b449cbcd4e8e6ebd2b3974a` | 281 / 1 / 281 | `p cnf 2958 27848` | 27848 | `344d279aaae0150e4c7bdfad7d17c3b1` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r49_diag_45_hand.json.gz` | `6bfe4da3cd0552d615035f563f166dbd` | 316 / 1 / 316 | `p cnf 3104 28759` | 28759 | `53aa34a72d95c1e718e60d4d20c0b54b` | s UNSATISFIABLE | s VERIFIED |

### #50  `.11111/11.1../1.1.1./.1.1../1...1./1....1`  (17 cells, |Stab(S)| = 1)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r50_diag_12_hand.json` | `d58176431add8395a512e93b1fecb8b0` | 24 / 1 / 24 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r50_diag_13_hand.json.gz` | `f6b3496b12eecab6b483acd64d9f8e71` | 317 / 1 / 317 | `p cnf 3117 28814` | 28814 | `ddbfeccdff3249c7200c3320b0cf3479` | s UNSATISFIABLE | s VERIFIED |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r50_diag_14_hand.json` | `be4be54057958e1817fec0e6a1ac4193` | 24 / 1 / 24 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r50_diag_15_hand.json` | `1d8a41a696f09afee401f9fa8b1f7f83` | 24 / 1 / 24 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r50_diag_23_hand.json.gz` | `2c0807b409300a67f5b55e62bf463497` | 1274 / 1 / 1274 | `p cnf 4000 35069` | 35069 | `82b1acf21e789aded55a9f730219e5cb` | s UNSATISFIABLE | s VERIFIED |
| {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r50_diag_24_hand.json.gz` | `1d0798f53968fff0aaeca225da9a5c7d` | 416 / 1 / 416 | `p cnf 3223 29549` | 29549 | `de714d059d474df839f6b52716c79e74` | s UNSATISFIABLE | s VERIFIED |
| {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r50_diag_25_hand.json.gz` | `a35d3f42c2eaab69f0d65cd17d840946` | 177 / 1 / 177 | `p cnf 2795 26742` | 26742 | `c4f8de5814972bf5854be8d10e53ea13` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r50_diag_34_hand.json.gz` | `034ad61cac4d8b95521ae09878e9a4fd` | 1249 / 1 / 1249 | `p cnf 4003 35062` | 35062 | `eb876d966ee0178f5b65d433522bab14` | s UNSATISFIABLE | s VERIFIED |
| {3,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4) | T(5,3) + 83 grown nodes (App. A) | `r50_diag_grow_53_out.json.gz` | `d70502cdb2a4d13dde9ee73ba01291c2` | 9500 / 1 / 9500 | `p cnf 39984 397477` | 397477 | `dec7440139716a4cd049c84fe9daaebf` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r50_diag_45_hand.json.gz` | `16b57e874b3e2abe9541ae8508e322e6` | 180 / 1 / 180 | `p cnf 2780 26655` | 26655 | `ba2b0a020db7a3ab6be73b61917b194f` | s UNSATISFIABLE | s VERIFIED |

### #51  `.11111/111.../1.1.../1..1../1...1./1....1`  (16 cells, |Stab(S)| = 12)

Cover: scheme **sum** (§2b), regions = orbits of unordered pairs of colours ≠ 0 under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(0,3) + D(3,0) ≥ D(0,1) + D(1,0); D(0,4) + D(4,0) ≥ D(0,1) + D(1,0); D(0,5) + D(5,0) ≥ D(0,1) + D(1,0); D(0,3) + D(3,0) ≥ D(0,2) + D(2,0); D(0,4) + D(4,0) ≥ D(0,2) + D(2,0); D(0,5) + D(5,0) ≥ D(0,2) + D(2,0) | T(1,2) | `r51_sum_12_hand.json.gz` | `0dd1865db279456493639901b1316685` | 718 / 6 / 4308 | `p cnf 4284 39490` | 39490 | `22bfe4bfcd794fffda4f414f3f7cc252` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | D(0,2) + D(2,0) ≥ D(0,3) + D(3,0); D(0,4) + D(4,0) ≥ D(0,3) + D(3,0); D(0,5) + D(5,0) ≥ D(0,3) + D(3,0); D(0,2) + D(2,0) ≥ D(0,1) + D(1,0); D(0,4) + D(4,0) ≥ D(0,1) + D(1,0); D(0,5) + D(5,0) ≥ D(0,1) + D(1,0) | T(3,1) | `r51_sum_31_hand.json.gz` | `c1db90aa563e94b62290caf11c889c60` | 1359 / 2 / 2718 | `p cnf 4268 37937` | 37937 | `25e22daea941e5068ceaa6e1e8e3f813` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(0,1) + D(1,0) ≥ D(0,3) + D(3,0); D(0,2) + D(2,0) ≥ D(0,3) + D(3,0); D(0,5) + D(5,0) ≥ D(0,3) + D(3,0); D(0,1) + D(1,0) ≥ D(0,4) + D(4,0); D(0,2) + D(2,0) ≥ D(0,4) + D(4,0); D(0,5) + D(5,0) ≥ D(0,4) + D(4,0) | T(3,4) | `r51_sum_34_hand.json.gz` | `5a7e42d791b071961d884cfc4793b921` | 178 / 2 / 356 | `p cnf 3054 28308` | 28308 | `a6fe0c03b47bdbdff64abff772298f06` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{3,1}, π = 012435; {1,5} = π{3,1}, π = 012534; {2,3} = π{3,1}, π = 021345 with u ↔ v; {2,4} = π{3,1}, π = 021435 with u ↔ v; {2,5} = π{3,1}, π = 021534 with u ↔ v; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #52  `.11111/111.../111.../1..11./1...1./1....1`  (18 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r52_diag_12_hand.json.gz` | `ff0c48f390e975163a0662a14c3daff4` | 189 / 2 / 378 | `p cnf 3186 29235` | 29235 | `50076f76e76c84b9e9d6c10c6a7c3241` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r52_diag_13_hand.json.gz` | `c4652a46cefcecb38458e46c8a7c0ff8` | 1360 / 1 / 1360 | `p cnf 4277 36793` | 36793 | `6e755a5b81ea3562bfd268a16ee66304` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 91 grown nodes (App. A) | `r52_diag_grow_51_out.json.gz` | `4f15f1cda61111d814d467baa0c731b9` | 14719 / 1 / 14719 | `p cnf 50626 479852` | 479852 | `24ed4cdb28b2a43fb5c4284744e66c20` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r52_diag_34_hand.json.gz` | `302a20f6725991d93acf7cdab6eca1ad` | 250 / 2 / 500 | `p cnf 3388 30557` | 30557 | `b860f4f0b713b5d799f0ae893cbf2192` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r52_diag_35_hand.json.gz` | `ac3d0f4623e81e08d33658397a557a62` | 154 / 2 / 308 | `p cnf 3240 29481` | 29481 | `166cf73515974a8d9e139daa8c1996a1` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435 with u ↔ v; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{5,1}, π = 021345; {4,5} = π{3,5}, π = 012435 with u ↔ v.

### #53  `.11111/11..1./1.11../1..1../1...1./1....1`  (17 cells, |Stab(S)| = 4)

Cover: scheme **sum** (§2b), regions = orbits of unordered pairs of colours ≠ 0 under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {3,4} | D(0,3) + D(3,0) ≥ D(0,1) + D(1,0); D(0,4) + D(4,0) ≥ D(0,1) + D(1,0); D(0,5) + D(5,0) ≥ D(0,1) + D(1,0); D(0,3) + D(3,0) ≥ D(0,2) + D(2,0); D(0,4) + D(4,0) ≥ D(0,2) + D(2,0); D(0,5) + D(5,0) ≥ D(0,2) + D(2,0) | T(1,2) | `r53_sum_12_hand.json.gz` | `23627fee07c4460e1d92c94d36c788fb` | 1403 / 1 / 1403 | `p cnf 4154 36122` | 36122 | `18434c27914ace8d2e7e1af27273f35d` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,4} | D(0,2) + D(2,0) ≥ D(0,1) + D(1,0); D(0,4) + D(4,0) ≥ D(0,1) + D(1,0); D(0,5) + D(5,0) ≥ D(0,1) + D(1,0); D(0,2) + D(2,0) ≥ D(0,3) + D(3,0); D(0,4) + D(4,0) ≥ D(0,3) + D(3,0); D(0,5) + D(5,0) ≥ D(0,3) + D(3,0) | T(1,3) | `r53_sum_13_hand.json.gz` | `8493c1c9b3dd94319f199c0e597dfb0a` | 1389 / 1 / 1389 | `p cnf 4116 35880` | 35880 | `776b5a5371a431eefb22869f16ed49eb` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {2,3} | D(0,2) + D(2,0) ≥ D(0,1) + D(1,0); D(0,3) + D(3,0) ≥ D(0,1) + D(1,0); D(0,5) + D(5,0) ≥ D(0,1) + D(1,0); D(0,2) + D(2,0) ≥ D(0,4) + D(4,0); D(0,3) + D(3,0) ≥ D(0,4) + D(4,0); D(0,5) + D(5,0) ≥ D(0,4) + D(4,0) | T(1,4) | `r53_sum_14_hand.json.gz` | `db623d97080b10264d78bfde87e25169` | 448 / 1 / 448 | `p cnf 3430 30823` | 30823 | `f65e1f7be21bb03af43fc8c5a56da6f0` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} {3,5} {4,5} | D(0,2) + D(2,0) ≥ D(0,1) + D(1,0); D(0,3) + D(3,0) ≥ D(0,1) + D(1,0); D(0,4) + D(4,0) ≥ D(0,1) + D(1,0); D(0,2) + D(2,0) ≥ D(0,5) + D(5,0); D(0,3) + D(3,0) ≥ D(0,5) + D(5,0); D(0,4) + D(4,0) ≥ D(0,5) + D(5,0) | T(1,5) | `r53_sum_15_hand.json.gz` | `27512cb12fdd9161ea5ff449e2256657` | 333 / 1 / 333 | `p cnf 3311 29994` | 29994 | `51f215a0ff3864354c05730097f5562d` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {3,4} = π{1,2}, π = 034125 with u ↔ v; {2,4} = π{1,3}, π = 021435; {2,3} = π{1,4}, π = 021435; {2,5} = π{1,5}, π = 021435; {3,5} = π{1,5}, π = 034125 with u ↔ v; {4,5} = π{1,5}, π = 043215 with u ↔ v.
