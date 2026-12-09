import Zitter

/-!
Checks that every theorem in the `Zitter` modules rests only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). Run with `lake env lean scripts/Axioms.lean`;
it fails with an error naming any theorem that uses another axiom or `sorryAx`.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ok : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    unless (`Zitter).isPrefixOf env.header.moduleNames[i]! do continue
    for name in env.header.moduleData[i]!.constNames do
      let some ci := env.find? name | continue
      unless ci matches ConstantInfo.thmInfo _ do continue
      n := n + 1
      let axs ← liftCoreM <| Lean.collectAxioms name
      let extra := axs.filter (!ok.contains ·)
      unless extra.isEmpty do bad := bad.push (name, extra)
  unless bad.isEmpty do
    throwError m!"theorems using non-standard axioms: {bad.toList}"
  logInfo m!"{n} theorems checked: all rest on propext, Classical.choice and Quot.sound"
