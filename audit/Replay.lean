import Lean.Replay

/-!
Extra verification tool, run as a separate process. Only Lean is imported
here. Follow references in proof terms and types, then submit that closed
set of declarations to Lean's kernel starting from an empty environment.
-/
open Lean

def closureOf (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"Missing dependency {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"Cannot replay unsafe or partial dependency {n}")
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"Unexpected axiom {n}")
      IO.println s!"Axiom {n}"
    seen := seen.insert n ci
    if let .inductInfo val := ci then
      todo := val.all ++ val.ctors ++ todo
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
  return seen

def main (args : List String) : IO Unit := do
  let mod :: names := args | throw (IO.userError "Expected a module and theorem names")
  if names.isEmpty then throw (IO.userError "Specify one or more theorems")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {}
  let roots := names.map String.toName
  let deps ← closureOf env roots
  IO.println s!"Replaying {deps.size} declarations from an empty kernel environment"
  (← IO.getStdout).flush
  let result ← (← mkEmptyEnvironment).toKernelEnv.replay deps
  for n in roots do
    let some (.thmInfo th) := result.find? n | throw (IO.userError s!"Missing theorem {n}")
    unless th.type == deps[n]!.type do throw (IO.userError s!"Type changed for {n}")
    IO.println s!"Replayed theorem {n}"
  IO.println "Kernel replay passed."
