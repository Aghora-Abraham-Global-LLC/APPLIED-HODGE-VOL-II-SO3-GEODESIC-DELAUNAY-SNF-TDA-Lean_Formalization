import Lean

open Lean

private def allowedAxiom (a : Name) : Bool :=
  a == `propext || a == `Quot.sound

private def jsonEsc (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\"" "\\\""

private def isUserTheorem (s : String) : Bool :=
  s.startsWith "AppliedHodgeVol2." &&
  (s.splitOn "._").length == 1 &&
  (s.splitOn ".match_").length == 1 && (s.splitOn ".eq_").length == 1 &&
  !(s.endsWith ".inj") &&
  !(s.endsWith ".injEq") &&
  !(s.endsWith ".sizeOf_spec")

private def checkModule (modName : Name) : IO UInt32 := do
  initSearchPath (<- findSysroot)
  let env <- importModules #[{ module := modName }] {} 0
  let some modIdx := env.getModuleIdx? modName
    | IO.eprintln s!"Module {modName} not found"
      return 1
  let thms := env.constants.fold (init := #[]) fun acc name ci =>
    if env.getModuleIdxFor? name == some modIdx then
      match ci with
      | .thmInfo _ =>
        if isUserTheorem name.toString then acc.push name else acc
      | _ => acc
    else acc
  let thms := thms.qsort (fun a b => a.toString < b.toString)
  if thms.isEmpty then
    IO.eprintln "No theorems found in AppliedHodgeVol2."
    return 1
  let ctx : Core.Context :=
    { fileName := "<audit>", fileMap := default, maxHeartbeats := 0 }
  let st : Core.State := { env := env }
  let mut entries : Array String := #[]
  let mut failures : Array String := #[]
  for name in thms do
    let (axs, _) <- Core.CoreM.toIO (Lean.collectAxioms name) ctx st
    let bad := axs.filter (fun a => !allowedAxiom a)
    let axStrs := axs.toList.map (fun a => s!"\"{jsonEsc a.toString}\"")
    if !bad.isEmpty then
      let bStr := ", ".intercalate (bad.toList.map Name.toString)
      failures := failures.push s!"{name}: disallowed axioms [{bStr}]"
    let clean := bad.isEmpty
    entries := entries.push
      s!"    \{\"name\": \"{jsonEsc name.toString}\", \"axioms\": [{", ".intercalate axStrs}], \"kernel_only\": {clean}}"
  IO.FS.createDirAll "generated"
  let body := ",\n".intercalate entries.toList
  let ok := failures.isEmpty
  let manifest :=
    "{\n" ++
    "  \"archive\": \"AppliedHodgeVol2\",\n" ++
    "  \"edition\": \"v2.0-Lean-Quad-Final\",\n" ++
    "  \"toolchain\": \"leanprover/lean4:v4.36.0\",\n" ++
    "  \"preprint_doi\": \"10.5281/zenodo.25195497\",\n" ++
    "  \"software_doi\": \"10.5281/zenodo.25234955\",\n" ++
    s!"  \"theorem_count\": {thms.size},\n" ++
    s!"  \"kernel_only\": {ok},\n" ++
    "  \"theorems\": [\n" ++ body ++ "\n  ]\n}\n"
  IO.FS.writeFile "generated/proof-manifest.json" manifest
  if !ok then
    for f in failures do IO.eprintln f
    return 1
  IO.println s!"AUDIT PASS: {thms.size} theorems in AppliedHodgeVol2 (KERNEL_ONLY, 0 sorry, 0 Classical.choice)."
  return 0

def main : IO UInt32 :=
  checkModule `AppliedHodgeVol2