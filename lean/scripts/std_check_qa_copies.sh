#!/bin/sh
# std_check_qa_copies.sh (lane L-LEAN-STD): the class (a) data lists of lean/ are those of lean_qa/.
# lean/Erdos811/QA/{Inflate,Core,Tree,FData,Pieces,RecData}.lean and lean/data/qa/records.txt are
# byte-identical to lean_qa's; lean/Erdos811/QA/Defs.lean is lean_qa's with the one change of
# lean_qa's merge plan (QA_PLAN.md §7: `import Erdos811.QA.ClassA` replaced by
# `import Erdos811.Census.Excluded`, which defines the same `ClassA`).  So after the merge of lean_qa
# the hypothesis `hcomp` of `Erdos811.Std.classAExcluded_of_complete` is the statement of
# `classA_complete`.
cd "$(dirname "$0")/../.."; ok=1
for f in Inflate Core Tree FData Pieces RecData; do
  cmp -s lean_qa/Erdos811/QA/$f.lean lean/Erdos811/QA/$f.lean || { echo "differs: QA/$f.lean"; ok=0; }
done
cmp -s lean_qa/data/qa/records.txt lean/data/qa/records.txt || { echo "differs: data/qa/records.txt"; ok=0; }
sed 's/^import Erdos811.QA.ClassA$/import Erdos811.Census.Excluded/' lean_qa/Erdos811/QA/Defs.lean | cmp -s - lean/Erdos811/QA/Defs.lean \
  || { echo "differs: QA/Defs.lean (beyond the import of ClassA)"; ok=0; }
a=$(grep -A3 '^/-- Class (a) (paper §7)' lean/Erdos811/Census/Excluded.lean)
b=$(grep -A3 '^/-- Class (a) (paper §7)' lean_qa/Erdos811/QA/ClassA.lean)
[ "$a" = "$b" ] || { echo "ClassA text differs"; ok=0; }
grep -q 'ceb2b5fa0bffc6aa1e2ac22310cec4cc  data/qa/records.txt' lean_qa/data/qa/MD5SUMS || { echo "records md5 line missing"; ok=0; }
[ "$(md5sum < lean/data/qa/records.txt | cut -c1-32)" = ceb2b5fa0bffc6aa1e2ac22310cec4cc ] || { echo "records md5 differs"; ok=0; }
[ $ok = 1 ] && echo "QA copies OK"
