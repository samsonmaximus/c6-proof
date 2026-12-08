**Targets 1 and 2 are closed: K(S) is Certified by the lane for sample support 55 and for J3+J3+(0,3),(3,0). Target 3, the 4-leaf star with centre, stays Open: every tree tried is FEASIBLE and the failing trees have actual words at their feasible D. Target 4: 9 of the 11 {4,1,1} classes are Certified (1, 2, 3, 11, 12, 17, 19, 23, 53); class 10 and the three stars with centre are open; the 19 {4,2} classes were scanned only in part (7 regions of 2 classes, all still open) and none closed. Nothing is refereed.**

What closed the supports is not the scan of hand trees but a smaller tree whose conditional words sit on rows the hand tree leaves out (§2). That tree type is new and is the first thing a referee should look at.

## 1. Statement

**K(S):** for every N there is no covering RF family of balanced words [N] → [6] with a pair (u,v) such that, after one colour permutation (and possibly exchanging u and v), supp D_uv = S exactly and (u,v) is of minimum agreement among the non-sc pairs of the family. **K(S | H)** is the same with D_uv restricted by the linear hypotheses H; it is what one certified instance with hypotheses proves.

## 2. What did it

The plain scan you asked for (every hand tree T(a,c) inside every region) closed one region only (J3+J3, region {0,3}, by T(1,2)). It was run on the three named supports (complete on the star, 25 s per tree on two regions of support 55, on region {0,3} of J3+J3) and not on target 4. What closed the rest is a change in where the conditional words sit.

- The hand tree T(a,c) has first word p covering an (a,a)-row in colour c, and 12 conditional words on the rows of A_g for g outside {a,c}.
- **T^c(a,c)**: the same first word, with the conditional words on the rows of A_c instead: "IF p has colour c on a row where u = v = c, some word covers one such row in colour c3", for the five c3 ≠ c. 7 nodes.
- **T^{ac}(a,c)**: the same for g ∈ {a,c}; 12 nodes. **T^pin(a,c)**: the same for g = a pinned colour; 7 nodes with one pinned colour.
- On the {4,1,1} classes (pinned colours 4 and 5) one tree does all the work: **T^{ac}(4,5)**, where p covers a row of the pinned class A_4 in the other pinned colour 5 and the conditional words sit on A_4 and A_5.
- These are ordinary conditional coverage nodes (trigger = a (u,v,p)-type that is not the requirement type of p). Same engine, same cut rule, `rverify.py` unchanged.
- Cover: the two largest diagonal cells among the **active** colours (pinned colours left out), one certified instance per orbit of pairs under Stab(S). For a support without pinned colours this is the cover of rounds 1 and 2.

Two facts worth keeping, both Evidence:

- **L1 inside a region is fast and sometimes decisive.** L1 (every first word in one instance, no conditional words) answers in about 1 s on the supports with pinned colours. It is FEASIBLE in the non-empty regions of support 55 and of the star, and INFEASIBLE in 9 regions of the {4,1,1} classes.
- **L2g inside a region did not finish**: 423 nodes, UNKNOWN at 300 s in two regions of support 55 that a 7-node tree then closed in 13 s and 58 s. A model of L2g restricts to a model of every T(a,c), so L2g FEASIBLE would have answered the whole hand-tree scan of a region at once; it never got there.
