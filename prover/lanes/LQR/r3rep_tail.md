## 6. What is open, with what was tried

**The 4-leaf star with centre (target 3): Open.** Region cover: the orbit {centre, leaf} is empty; the orbit {leaf, leaf} is all of D-space up to the symmetry of the leaves. In that region, one instance per orbit of first words, with first words on the centre rows (0,0), on leaf rows and on the pinned rows (5,5) all included:

| tree family | instances | answer |
|---|---|---|
| single first word, no conditional words | 20 | all FEASIBLE |
| L1 (all 62 first words) | 1 | FEASIBLE at D(0,0) = 0.2 λ, leaves 0.2 λ each |
| hand trees T(a,c) (the scan you asked for) | 14 | all FEASIBLE |
| T^c, T^{ac}, T^pin | 14 each | all FEASIBLE |
| off-diagonal first words with words on A_c | 6 | all FEASIBLE |
| T*(a,c): all 30 conditional words | 14 | all FEASIBLE (five of them after 55 to 131 s) |
| L1 with the T^pin words under every diagonal first word (213 nodes) | 1 | UNKNOWN at 200 s |
| L1 with the T^c words under every diagonal first word (213 nodes) | 1 | UNKNOWN at 200 s |
| sorted sub-region n_1 ≤ n_2 ≤ n_3 ≤ n_4: T^c and T^pin, all 30 first words | 55 | all FEASIBLE |

- A model of T*(a,c) restricts to a model of every tree with that first word and conditional words of the kind "(g,g,g)→c3". So no tree with one diagonal first word and conditional words of this kind closes the region, whatever the cap.
- **Feasible D** (128 points): 37 at the symmetric point D(0,0) = 0.2 λ with four leaves of 0.2 λ; 55 with one heavy leaf (0.43 to 0.79 λ); 24 with one light leaf and three equal heavy leaves; 12 others. n = λ − D(0,0) runs from 0.667 λ to 0.988 λ. None lies in n ≤ 0.65 λ, which agrees with the ref1 result there.
- **Word level at those D** (N = 48 and 60, models brute-force checked): the hand tree T(3,0) at the symmetric point is SAT; T*(0,5) (a centre-row first word with all 30 conditional words) at D(0,0) = 1 row, leaves (1,1,1,4), λ = 8 is SAT; L1 (all 62 first words at once) at the symmetric point is SAT. So these trees have words where the engine says FEASIBLE: the designs are wrong for the star, the caps are not the issue.
- Not tried on the star: growth, splits other than the order of the leaves (n-slices excluded as instructed), two-first-word trees other than through the L1 designs.

**Target 4, open classes.** {4,1,1}: class 0 (the 3-leaf star with centre) and class 10 (one region); T^{ac}(4,5), which closes the other nine, is FEASIBLE in both. Stars with 3, 4, 5 leaves: all open. {4,2}: none closed; these classes have no pinned colour, and the 7 regions (of classes 2867 and 5103) that I reached with T^{ac} gave FEASIBLE or UNKNOWN (cap 12 s) for every first word.

## 7. Not done, trade-offs, process notes

- **The {4,2} classes were not scanned completely.** Done for all of them: the emptiness check of every region. Done in part: L1 inside the region (often UNKNOWN at 8 to 30 s on these supports) and the T^{ac} scan (the table of §4 says how many regions). A {4,2} class listed as Open is undecided by this report.
- **RG inside regions was not run.** RG has join nodes, which `rverify.py` does not implement; such certificates could only be checked by `dqverify.py`.
- **Growth inside regions was not run** (`rgrow3.py` exists; the queued runs became moot when support 55 closed).
- **L2g inside a region** was run in two regions only (UNKNOWN at 300 s). Union designs of 100 to 400 nodes did not decide anything within my caps; small trees did.
- **The hand-tree scan of support 55** at 25 s per tree was mostly UNKNOWN (16 of 21 and 21 of 30 instances in the two regions scanned) and was not continued once the regions closed. In region {1,2} the hand tree T(3,5) is FEASIBLE with 9 conditional nodes active, while T^c(3,5), the same first word with the conditional words on A_5, is the certificate.
- The queue daemon reached its shell limit once (10:41 UTC) and was restarted; the job it was running had a checkpoint and continued.
- Several passes were stopped by me when they were clearly unproductive at their cap (L1 at 30 s on the {4,2} classes; T^pin with two pinned colours at 20 s; "L1 with the T° words" at 75 s, four regions, all UNKNOWN); each is in the scan log.
- One engine or solver process at a time through a restartable queue (`rq3.sh`, `queue3.txt`); assembling the documents and the cover checks ran as a second light Python process.
- Caps were short (12 to 40 s per tree in most scans, 300 s for L2g). An UNKNOWN answer is undecided and nothing more.
- The interim message gave the engine times of the three support-55 kills as 13 s, 58 s and 84 s; the last two are totals over two invocations with checkpoint (cap 15 s, then 75 or 90 s).
- No git command was run, no file of another lane was changed, `RPROOF.md` and `RPROOF2.md` were not edited. L-QT's triangle-rule engine was not used.

## 8. Files (all under `prover/lanes/LQR/`)

- `RPROOF3.md` (assembled by `rfinal3.py` from `RPROOF3_head.md`, `RPROOF3_tail.md`, the certificate files and the logs): statement, tree families, cover "act", tables per region with hypotheses, instance, certificate, md5, cuts, header, CNF md5, verdicts; cover tables; engine answers in the open regions with D; word-level tests; referee checklist; reproduction.
- Certificates of round 3: `certs/b<IDX>_*.json[.gz]` (IDX = 1055, 2001, 2004, 100000 + class).
- New scripts: `rscan3.py` (scan of first words and tree families inside a region), `rgrow3.py`, `rclass3.py`, `rstat3.py`, `rvq3.py`, `rcover3.py` (pair cover and order cover from the certificate files), `rwl3.py`, `rkill3.py`, `rfinal3.py`, `rreport3.py`, `rq3.sh`, `qadd3.py` and the queue fragments `q*.sh`; changed: `rlist.py` (class (b) supports, `load('x')`), `rsum.py` (scheme `act`).
- Logs: `logs/` (copies of the scratch logs: `scan3.jsonl`, `rv.jsonl`, `rval.jsonl`, `rwl3.jsonl`, `rkill3.jsonl`, `cover3.jsonl`, `xv.log`, `queue3.log`).
