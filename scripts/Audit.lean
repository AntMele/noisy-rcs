import NoisyRCS
import Lean.Util.CollectAxioms

/-! Inspect every kernel declaration originating in a project module, including
private and generated declarations. Check the transitive dependency closure
once, sharing the visited set between declarations. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.modules, data in env.header.moduleData do
    if (`NoisyRCS).isPrefixOf mod.module then
      names := names ++ data.constNames
      IO.println s!"{mod.module}    {data.constNames.size} declarations"
  if names.isEmpty then throwError "No project declarations found"
  let scan : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, report) := (scan.run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in report.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Checked {names.size} declarations. Axioms used: {report.axioms}"
