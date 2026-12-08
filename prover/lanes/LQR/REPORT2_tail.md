## 7. Feasible answers recorded (engine answers about one tree in one region, not statements about families)

Full table: `RPROOF2.md` §5 (D in units of λ, active conditional nodes, defect = mass of D outside the best sc mask, of 6 λ).

- Round-1 trees T(d,c2), T(c2,d) in their own region: no conditional node active and defect 0.12 to 0.33 λ in #19 {3,5}, #10 {0,5}, #10 {3,5}; conditional nodes active and defect 0.42 to 0.93 λ in #19 {1,2}, #10 {0,1}, #4 {1,2}, #4 {3,4}, #8 {4,5}. The defect number does not separate "near-sc" from "another kind" sharply (other scan trees are FEASIBLE with six active nodes at defect 0.14 to 0.18 λ), so I report the numbers and make no claim about kinds.
- What you asked for a feasible D "of another kind": at an integer version of that D the failing tree does have words (six regions tested, N = 66 to 144, all SAT and brute-force checked). So for those trees the design was wrong at that D; the cap was not the problem. The fix was the first word.
- UNKNOWN answers of the scans (cap 50 to 150 s per tree) are undecided and nothing more.

## 8. Not done, trade-offs, process notes

- Not run because they became unnecessary: growth in region {1,2} of #19, the S3 design and the split on D(1,2) for #4, growth for #8, off-diagonal first words, the RG / L2g designs, L-QT's triangle-rule engine. No certificate of this report uses L-QT's rule.
- One certificate per region; I did not look for smaller or split-free alternatives (#19 {3,5} keeps its split with an 86-node half, `p cnf 49197 500678`, 20.3 MB as .json.gz).
- One engine or solver process at a time through a queue. The assembly of the documents and the cover check ran as a second Python process; each run decompresses the two large certificates and takes one to three minutes of one core, several times while a queue job was running. The queue daemon reached the 2-hour limit of its shell at 08:31 UTC and was stopped by the harness in the middle of the last job (second-verifier run on the largest certificate); I re-ran that one job alone and it finished.
- A bug in my resume loop (`runres2.sh` looked for the word UNKNOWN anywhere in the output, and the history of a finished run contains it) started a useless third invocation of the #19 growth run after its certificate was already exported; I killed it after about 25 minutes. The certificate of record is the one from the second invocation and is the one verified. Fixed.
- `rgrow.py`: on resume, the reload of saved cuts now counts against the budget of the invocation.
- `RPROOF.md` was not edited. `rfinal.py` no longer writes to it.

## 9. Files (all under `prover/lanes/LQR/`)

- `RPROOF2.md`: statement, device, tables per region (hypotheses, instance, certificate, md5, cuts, header, CNF md5, verdicts), symmetries, cover check for every pair, feasible data, validation, node lists of grown instances. Assembled by `rfinal2.py` from `RPROOF2_head.md`, `RPROOF2_open.md`, `RPROOF2_tail.md` and the certificate files and logs.
- New certificates: `certs/r19_reg12_T15.json`, `certs/r19_reg12_T25.json` (extra), `certs/r19_diag_grow_53_out_01le11.json.gz`, `certs/r19_diag_grow_53_out_11le01.json.gz`, `certs/r10_reg01_T03.json`, `certs/r10_reg35_T34.json`, `certs/r4_reg34_T15.json`, `certs/r4_reg12_T13.json.gz`, `certs/r8_reg45_T42.json`. No stored file is above 21 MB.
- New scripts: `rscanreg.py` (scan of hand trees in a region), `rreg2.py`, `rcover2.py` (cover from certificates alone), `rkill2.py`, `rgrowwl.py`, `rprobe2.py`, `rprobeq.py`, `rvalq2.sh`, `rxwlq.sh`, `rxv.sh`, `rq2.sh`, `qadd.py`, `rfinal2.py`, `rreport2.py`; changed: `rgrow.py`, `rgrowsum.py` (option `reg=a,b`), `runres2.sh`, `rvq.py` (option `force`), `rstatus.py`, `rreport.py`, `rfinal.py`.
- Logs: `logs/` (copies of the scratch logs: `round2.jsonl`, `scanreg.jsonl`, `rv.jsonl`, `grow.jsonl`, `growx.jsonl`, `rval.jsonl`, `rgrowval.jsonl`, `rgrowwl.jsonl`, `rkill2.jsonl`, `probe2.jsonl`, `cover2.jsonl`, `xv.log`, `queue2.log`).
