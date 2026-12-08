import Lean.Replay
import Lean.Util.Path

open Lean

/- Run with `lake env lean --run ReplayProject.lean` after a library build.
   Only external dependencies enter the initial environment. Each project's
   compiled proof terms are resubmitted to Lean's kernel in dependency order. -/

private def isProjectModule (n : Name) : Bool :=
  (`SixVertexJams).isPrefixOf n || (`AggarwalHuang).isPrefixOf n

private structure Modules where
  seen : Std.HashSet Name := {}
  externalImports : Array Import := #[]
  ordered : Array (Name × ModuleData × CompactedRegion) := #[]

private partial def visit (name : Name) (state : IO.Ref Modules) : IO Unit := do
  if (← state.get).seen.contains name then return
  state.modify fun s => { s with seen := s.seen.insert name }
  if !isProjectModule name then
    state.modify fun s => { s with externalImports := s.externalImports.push {module := name} }
    return
  let (data, region) ← readModuleData (← findOLean name)
  for dep in data.imports do visit dep.module state
  state.modify fun s => { s with ordered := s.ordered.push (name, data, region) }

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let state ← IO.mkRef ({} : Modules)
  visit `SixVertexJams state
  visit `AggarwalHuang state
  let s ← state.get
  IO.println s!"Project modules: {s.ordered.size}. External direct imports: {s.externalImports.size}."
  let mut env ← importModules s.externalImports {} 0 (loadExts := false)
  let mut count := 0
  let mut skipped := 0
  let mut repeated := 0
  for ((name, data, _), idx) in s.ordered.zipIdx do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if skipped < 10 then IO.println s!"Executable helper excluded from logical replay: {ci.name}"
        skipped := skipped + 1
        continue
      if ci.isAxiom then throw <| IO.userError s!"Project axiom {ci.name} in {name}"
      if let some prior := env.toKernelEnv.find? ci.name then
        if prior.type != ci.type then
          throw <| IO.userError s!"Conflicting repeated type for {ci.name} in {name}"
        if let .thmInfo info := ci then
          let fresh := Name.num (Name.str `IndependentReplay "duplicate") repeated
          let copy := ConstantInfo.thmInfo { info with name := fresh }
          decls := decls.insert fresh copy
        else if prior.value? != ci.value? then
          throw <| IO.userError s!"Conflicting repeated definition {ci.name} in {name}"
        repeated := repeated + 1
        continue
      decls := decls.insert ci.name ci
    try
      -- The elaborator tracks normalized private names within a single
      -- module. Preserve the checked kernel environment across modules.
      env := Environment.ofKernelEnv env.toKernelEnv
      env ← Environment.replay decls (env.setMainModule name)
    catch e =>
      throw <| IO.userError s!"Kernel replay failed in {name}: {e}"
    count := count + decls.size
    if (idx+1) % 50 == 0 then
      IO.println s!"Replayed {idx+1}/{s.ordered.size} modules, {count} declarations."
      (← IO.getStdout).flush
  IO.println s!"PASS: kernel replay accepted {count} safe, total declarations from {s.ordered.size} project modules. Repeated entries: {repeated}. Unsafe/partial executable helpers skipped: {skipped}."
