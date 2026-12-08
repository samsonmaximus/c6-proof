# L-QR round 3: the scan of first words on class (b) supports (full diagonal)

Status: written by the lane, unrefereed. Labels: Proved / Certified / Evidence / Open.
`RPROOF.md` (round 1) and `RPROOF2.md` (round 2) are fixed texts and are not changed. This file is self-contained as far as
statements go; proofs of the general lemmas are in `RPROOF.md` §1–§3 (ref1, REF_32) and `LQD/DPROOF.md` (ref1, REF_28, REF_29).

## 0. Setting and statement

Words are balanced maps [N] → [6], λ = N/6. RF = no rainbow hexagon; covering = every (row, colour) cell is hit.
D_pq(a,b) = #{x : p(x) = a, q(x) = b}; agr = trace of D; sc = support inside one of the 20 masks.
**Rule of record:** (u, v) is a non-sc pair of minimum agreement among the non-sc pairs of Π; then any two words p, q of Π
satisfy sc(p,q) or agr(p,q) ≥ agr(u,v).

> **K(S).** For every N there is no covering RF family Π of balanced words [N] → [6] with a pair (u, v) such that, after one
> colour permutation applied to all words (and possibly exchanging the names u and v), supp D_uv = S exactly and (u, v) is of
> minimum agreement among the non-sc pairs of Π.

> **K(S | H).** The same with the extra condition that D_uv satisfies the linear hypotheses H. This is what ONE certified
> instance with hypotheses H proves (Theorem 3.2 of `DPROOF.md`); it is a statement about a region of D-space, for every N.

S is written as six rows of the 6 × 6 pattern (row = colour of u, column = colour of v). All supports of this file contain the
whole diagonal (class (b)). A colour g is **pinned** in S if (g,g) is the only cell of S in row g and in column g (then
D(g,g) = λ); the other colours are **active**.

## 1. Instances and covers

- **Instance** = (S, hypotheses, tree); hypotheses are integer linear inequalities Σ coef(s)·D(s) ≥ 0 on D = D_uv.
- **First word** (a,b)→c: a word p covering a row of (u,v)-type (a,b) ∈ S in colour c (it exists: Π is covering and the type
  is present because supp D_uv = S). **Conditional words below p**, for a set Γ of pairs (g, c3) with (g,g) ∈ S and c3 ≠ g:
  for every (g, c3) ∈ Γ: IF a row of (u,v,p)-type (g,g,g) exists (p has colour g on a row of A_g := {x : u(x) = v(x) = g}),
  a word q covers one such row in colour c3. These are conditional coverage nodes in the sense of `DPROOF.md` §1: the trigger
  type (g,g,g) is not the requirement type of p, and the word exists whenever the trigger holds because Π is covering.
  The trees used, all with a diagonal first word (a,a)→c unless stated:
  - **T(a,c)** (hand tree of rounds 1–2): Γ = {(g,c3) : g ∉ {a,c}, c3 ∉ {a,c,g}}; 12 conditional words, 14 nodes.
  - **T^c(a,c)**: Γ = {(c,c3) : c3 ≠ c}: the conditional words sit on the rows of A_c, c being the colour p used on the
    covered row; 5 words, 7 nodes. **T^{ac}(a,c)**: the same for g ∈ {a,c}; 10 words, 12 nodes.
  - **T^pin(a,c)** (S with pinned colours): Γ = {(g,c3) : g pinned, c3 ≠ g}; 5 words per pinned colour.
  - **T\*(a,c)**: Γ = all 30 pairs; 32 nodes. It contains T(a,c), T^c(a,c), T^{ac}(a,c) and T^pin(a,c) as sub-trees.
  - **T°(a,c)** (S with two pinned colours g, h): Γ = {(g,h), (h,g)}; 4 nodes. This is L-QT's 4-node tree.
  - Off-diagonal first words (a,b)→c, a ≠ b, c ∉ {a,b}, with Γ on g ∉ {a,b,c} (6 words) or on g = c (5 words).
  - **L1**: every first word (a,b)→c, (a,b) ∈ S, c ∉ {a,b}, in one instance, no conditional words (L-QD's design L1);
    **L2g**: L1 with the 12 words of T(a,c) under every diagonal first word (L-QD's design L2g; it contains every T(a,c)).
  RF on every triple of words inside a node, the rule of record on every pair inside a node other than (u,v).
  A sub-tree remark used in §3–§4 (Evidence only): a model of an instance restricts to a model of every instance with the same
  hypotheses and a subset of its nodes closed under parents; so FEASIBLE for L2g gives FEASIBLE for every T(a,c) at the same D.
- **Tree and region are independent** (`RPROOF2.md` §1): any tree may be used with any hypotheses.
- **Cover "act"** (A = active colours of S, |A| ≥ 2). H_act(d,c2): D(d,d) ≥ D(g,g) and D(c2,c2) ≥ D(g,g) for all
  g ∈ A ∖ {d,c2}. Every D satisfies H_act(d,c2) for the two largest of the cells D(g,g), g ∈ A (ties arbitrary).
  If (π, sw) ∈ Stab(S) (image of S equal to S, with transposition if sw = 1) and Π is a counterexample to K(S), then π applied
  to all words (u, v exchanged if sw = 1) is a counterexample whose matrix is the image of D (`RPROOF.md` Lemma 2.1); π maps
  pinned colours to pinned colours and active to active, because being pinned is a property of S that the map preserves.
  So one certified instance per orbit of unordered pairs of A under Stab(S) proves K(S). (For S without pinned colours this is
  the cover "diag" of rounds 1–2. Pinned colours are left out of the comparison because D(g,g) = λ there, which would make
  every region not containing g empty and the remaining regions weaker.)
- **Free**: an instance without hypotheses proves K(S) by itself (no cover, no symmetry).
- **Split** of a region by a linear form h: two certified instances with the hypotheses of the region plus h ≥ 0, resp. −h ≥ 0.
- **Empty clause**: a verified cut whose clause is empty refutes its instance by itself.

## 2. Certification

`rverify.py` (md5 98cff4b91b6186ad6e0128f0367e96e6, unchanged since round 1): legality of the instance; CNF rebuilt from the
definitions; every stored cut and every image under every instance automorphism re-derived from its integer multipliers in
exact arithmetic; CaDiCaL with DRAT and drat-trim; md5 of the uncompressed certificate and of the CNF, header, clause count.
"Certified" = all cuts verified, `s UNSATISFIABLE`, `s VERIFIED`, header = file count (or one verified cut with empty clause).
The cover of a support is re-derived from the certificate files alone by `rcover3.py` (§4).
