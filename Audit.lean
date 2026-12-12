import Lotto
import Lean.Util.CollectAxioms

/-!
Fail on any dependency outside Lean's three standard logical axioms.
The concrete six rows in the text file are compared with the formal witness.
Run from the repository root with lake env lean Audit.lean.
-/

open Lotto Lean

#check Lotto.threshold
#check Lotto.extension_threshold
#check Lotto.five_iff
#check Lotto.five_minimum_iff
#check Lotto.six_interval
#check Lotto.minimum29
#check Lotto.minimum30
#check Lotto.minimum31
#check Lotto.witness31_valid

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [``Lotto.threshold, ``Lotto.extension_threshold, ``Lotto.not_minimum_r,
    ``Lotto.extra_interval, ``Lotto.five_iff, ``Lotto.five_minimum_iff,
    ``Lotto.six_interval, ``Lotto.minimum29, ``Lotto.minimum30, ``Lotto.minimum31,
    ``Lotto.witness31_valid, ``Lotto.Search.runFive, ``Lotto.Search.runSix]
  for name in targets do
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {name}"
    logInfo m!"{name} uses {deps}"

run_cmd do
  let raw ← IO.FS.readFile "witness-31.txt"
  let rows := (raw.trim.splitOn "\n").toArray
  unless rows.size = 6 do throwError "Expected exactly six rows"
  for i in List.finRange 6 do
    let parts := (rows[i.val]!.trim.splitOn " ").filter (· != "")
    let some nums := parts.mapM String.toNat? | throwError "Invalid numeral in row {i.val+1}"
    unless nums.length = 11 && nums.toFinset == Lotto.witness31 i do
      throwError "Mismatch in row {i.val+1}"
  logInfo "All six rows of witness-31.txt match the proved design."
