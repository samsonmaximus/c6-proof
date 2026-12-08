## 6. What is open, what was tried there, what was not done

**Open: the 4-leaf star with centre (2004).** Its cover has two orbits. The orbit {0,x} is empty-handed for a trivial reason
(L1 inside it is INFEASIBLE; D(0,0) ≥ D(x,x) is impossible because D(0,0) = λ − Σ n_i and D(x,x) = λ − n_x). The orbit
{x,y} of two leaves is all of D-space up to the symmetry of the leaves (the two smallest leaves are x and y), and it is open.
Tried there, one instance per orbit of first words under the stabiliser of the region, every first word (a,a)→c with a = 0
(centre rows), a = a leaf, a = 5 (pinned) included:

- every single first word without conditional words; L1 (all 62 first words): FEASIBLE at D(0,0) = 0.2 λ, leaves 0.2 λ each;
- the hand trees T(a,c), 14 orbits: all FEASIBLE (so the plain scan asked for is answered: no hand tree closes the region);
- T^c, T^{ac}, T^pin, 14 orbits each, and the off-diagonal first words with words on A_c: all FEASIBLE;
- T\*(a,c) (all 30 conditional words), 14 orbits: all FEASIBLE (five of them after 55 to 131 s, with checkpoint). A model
  of T\*(a,c) restricts to a model of every tree with first word (a,a)→c and conditional words of the kind (g,g,g)→c3, so no
  tree with one diagonal first word and conditional words of that kind closes the region;
- L1 with the T^pin words, and L1 with the T^c words, under every diagonal first word (213 nodes): UNKNOWN at 200 s each;
- in the sorted sub-region D(1,1) ≥ D(2,2) ≥ D(3,3) ≥ D(4,4) (n_1 ≤ n_2 ≤ n_3 ≤ n_4; all of D-space up to symmetry):
  T^c and T^pin for all 30 first words: all FEASIBLE.

The 128 feasible points found: 37 at the symmetric point D(0,0) = 0.2 λ with four leaves of 0.2 λ; 55 with one heavy leaf
(0.43 to 0.79 λ); 24 with one light leaf and three equal heavy leaves;
12 others. n = λ − D(0,0) ranges from 0.667 λ to 0.988 λ: none lies in n ≤ 0.65 λ, where the star is ref1-dead, so the
answers are consistent with that result. Word-level tests at some of these D are in §5.
Not tried on the star: growth; two first words in one tree other than through the L1 designs; splits by anything but the
order of the leaves (the n-slices were excluded by instruction).

**Open: the classes of §4 not marked Certified.**
- {4,1,1}: class 0 (the 3-leaf star with centre; region {1,2}) and class 10 (region {2,3}). In both, T^{ac}(4,5), the tree
  that closes the other {4,1,1} classes, is FEASIBLE; L1, T^c, T^{ac} for all first words are FEASIBLE; some T^pin trees and
  "L1 with the T° words" are UNKNOWN at 20 s and 75 s (class 0).
- The stars with centre: 3 leaves (class 0), 4 leaves (class 61 = 2004), 5 leaves (class 2839: T^c for all first words FEASIBLE).
- {4,2} (19 classes, no pinned colour): none closed. T^{ac} for every first word was run in 7 regions of 2 classes (2867 and
  5103; cap 12 s): FEASIBLE or UNKNOWN in all. In the other regions only the emptiness check and, in part, L1 were run;
  nothing says that the scan fails there.

**Not done.**
- A complete scan of the {4,2} classes (time: one engine process, about three hours in all): §4 says per region what was run.
- RG inside regions (L-QD's design with join nodes): `rverify.py` does not implement join nodes, so such certificates could
  only have been checked by `dqverify.py`. Not run.
- Growth inside regions (`rgrow3.py` exists and was not needed for the two supports that closed; it was not run on the star).
- L2g inside a region was run in two regions of support 55 only and was UNKNOWN at 300 s (423 nodes) in both; both regions then
  fell to a 7-node tree. A union design is not a substitute for the scan of small trees at these caps.
- The 25-second scan of the hand trees in the regions {1,2} and {2,3} of support 55 was mostly UNKNOWN and was not continued
  after the regions closed; the hand tree T(3,5) is FEASIBLE in region {1,2} (9 conditional nodes active) where T^c(3,5),
  the same first word with the conditional words on A_5, is the certificate.
