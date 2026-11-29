import InputCNF

def main (args : List String) : IO Unit := do
  let some p := args[0]?.bind String.toNat? | return
  let f := OMA.Endpoint120.caseFormula p
  let out ← IO.getStdout
  out.putStrLn s!"p cnf 218 {f.clauses.size}"
  for row in f.clauses do
    let strs := row.map (fun (i,pos) => (if pos then "" else "-") ++ toString (i+1))
    out.putStrLn (String.intercalate " " strs ++ " 0")
