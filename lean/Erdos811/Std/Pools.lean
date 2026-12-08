/-
The cut pools of record of the class (a) standard instances (lane L-LEAN-STD), as text: one cut
vector per line in the format of `r45lib.py` (`lean/data/std/`, written by
`lean/scripts/std_pools.py` from lane L-QH's pickles; md5s in `lean/data/std/MD5SUMS`).

* `pool3off`, `pool3diag`: the three-word pools of the tables of record (`uni2_state/engine.pkl`;
  2,769 and 3,353 cuts, LQH cut-set md5 f460f2d1…, e13fc4ce…);
* `pool4off`, `pool4diag`: the four-word pools (`uni4_state/engine4.pkl`; 4,387 and 6,605 cuts);
* `af3off`, `af3diag`: the three-word pools of the forcing cubes (`qa_state/state_af.pkl`;
  3,383 and 3,676 cuts).

Only data: the checker (`Erdos811/Std/Check.lean`) checks every cut it uses.  No Mathlib.
-/
namespace Erdos811.Std

def pool3off : String := include_str "../../data/std/pool3_off.txt"
def pool3diag : String := include_str "../../data/std/pool3_diag.txt"
def pool4off : String := include_str "../../data/std/pool4_off.txt"
def pool4diag : String := include_str "../../data/std/pool4_diag.txt"
def af3off : String := include_str "../../data/std/af3_off.txt"
def af3diag : String := include_str "../../data/std/af3_diag.txt"

end Erdos811.Std
