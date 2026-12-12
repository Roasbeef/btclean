import BtcLean.Impl.ISA.RV64.Finality
import BtcLean.Impl.ISA.RV64.Tokenizer
import Lean

/-!
  # Check the proof dependencies of the RV64 replays

  The original proofs and the block proofs share contracts and trace
  composition lemmas. Inspect the elaborated dependencies, including types.
  Use the original results as controls for the two manual step rules.
-/

open Lean BtcLean.Impl
open BtcLean.Impl.Btcd.RiscV

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for child in c.getUsedConstantsAsSet do visit env child

run_cmd do
  let env ← getEnv
  let deps := fun n => ((visit env n).run {}).2
  let original := [(``returns_isLockTimeSatisfied, ``decodedStep),
    (``Tokenizer.returns_one_of_barrier_disabled, ``Text.decodedStep),
    (``Tokenizer.returns_one_of_barrier_room, ``Text.decodedStep)]
  for (n, rule) in original do
    unless (deps n).contains rule do throwError "control {n} did not reach {rule}"
  for n in [``ISA.RV64.both_layouts, ``ISA.RV64.Tokenizer.returns_one_of_barrier_disabled,
      ``ISA.RV64.Tokenizer.returns_one_of_barrier_room] do
    let used := deps n
    for (proof, rule) in original do
      if used.contains proof || used.contains rule then
        throwError "{n} depends on a manual proof or step rule"
    unless used.contains ``ISA.RV64.finishes_block do
      throwError "{n} does not use the checked block rule"
    logInfo m!"{n} uses checked blocks and excludes both manual step rules"
