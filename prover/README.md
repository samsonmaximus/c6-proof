# Certificate data

These directories hold the inputs from which `lean/scripts/rebuild_from_clone.sh` regenerates the proof
files that Lean checks, together with the independent verifiers and the records of the original runs. The
names are those of the working repository ("lanes" were the work units of the project; `REF_n` were
checking sessions). They are kept unchanged because the scripts and the Lean sources refer to them by path.

| Directory | Part of the proof | Where in the paper (roughly) |
|---|---|---|
| `lanes/LQD/` | single-support certificates of the tree-coupled engine; the worked example `certs/t3_c21_00_11.json` and its independent verifier `dqverify.py` | §7, §7.3 |
| `lanes/LQT/` | certificates with the triangle rule inside the measure-coupled engine | §§7–8, App. C |
| `lanes/LQR/` | the residual class (a) supports: region covers and coupled trees | App. C.5, §9.2 |
| `lanes/LQC/` | class (b): the universal depth-1 instance and the cube rule; stored pools of cuts | App. C.2, §9.3 |
| `lanes/LAUD/` | accounting of class (b) | §9.3 |
| `lanes/REF_45/` | records used for class (a), non-forcing supports | §9.2 |
| `lanes/LLEAN*/` | records of the Lean lanes: checksums of the proof files that the rebuild compares against | §12.3 |
| `../pc_jobs/LQC_cover_pc/` | packed cube-cover pools from the PC runs (unpacked by the rebuild) | §9.3 |

Each lane directory has a `REPORT*.md` or `*PROOF.md` written when the lane finished. Those files are
working records, not part of the proof. The proof is the paper, or the Lean development in `../lean/`.
