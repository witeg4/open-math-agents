import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat Std.Tactic.BVDecide

/-- Parse the single-line-per-clause DIMACS written by the search program. -/
def readFormula (text : String) : Except String (CNF Nat) := do
  let mut clauses := #[]
  let mut declared : Option (Nat × Nat) := none
  for line in text.splitOn "\n" do
    let tokens := (line.splitOn " ").filter (· != "")
    match tokens with
    | [] | "c" :: _ => pure ()
    | ["p","cnf",n,m] =>
      let some nn := n.toNat? | throw "bad variable count"
      let some mm := m.toNat? | throw "bad clause count"
      if declared.isSome then throw "duplicate header"
      declared := some (nn,mm)
    | _ =>
      let some (nn,_) := declared | throw "missing header"
      if tokens.getLast? != some "0" then throw "unterminated clause"
      let mut clause : Array (Literal Nat) := #[]
      for tok in tokens.dropLast do
        let some v := tok.toInt? | throw "bad literal"
        if v == 0 || v.natAbs > nn then throw "literal out of range"
        clause := clause.push (v.natAbs-1, decide (v>0))
      clauses := clauses.push clause.toList
  let some (_,mm) := declared | throw "missing header"
  if clauses.size != mm then throw "wrong clause count"
  return ⟨clauses⟩

def main (args : List String) : IO Unit := do
  let [cnfPath,proofPath] := args | throw (IO.userError "expected a DIMACS and an LRAT file")
  let cnf ← IO.ofExcept (readFormula (← IO.FS.readFile cnfPath))
  let proof ← IO.ofExcept (LRAT.parseLRATProof (← IO.FS.readBinFile proofPath))
  if !LRAT.check proof cnf then throw (IO.userError "LRAT verification failed")
  IO.println s!"verified {cnf.clauses.size} clauses"
