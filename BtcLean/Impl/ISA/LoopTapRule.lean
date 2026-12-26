import BtcLean.Impl.ISA.LoopWitnessRule
import BtcLean.Impl.ISA.Spend.ScriptPathVerdict
import BtcLean.Script.Spend.Properties

/-!
  # The rule for a spend by a tapscript in btcd's loop

  This module does not depend on the architecture.

  Checked claims:
  * If the control block commits to a tapscript that parses and has no OP_SUCCESS opcode,
    `verifyScript` accepts exactly if the output key is true as a stack item, the witness has
    at most 1000 items for the script, none is longer than 520 bytes, and the script runs with
    the BIP342 budget and leaves exactly one item, which is true.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script
open BtcLean.Script.Interpreter (run)
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Impl.ISA.Spend (earlyVerdict)

variable {flags : Flags} {ctx : Context} {spend : SpendContext}
  {witness inputs stack : List (List UInt8)} {key control script : List UInt8}

/-- The verdict of the loop from the end of the locking script on. That script ends with
`stack`. -/
def TapRule (ctx : Context) (spend : SpendContext) (witness inputs : List (List UInt8))
    (script : List UInt8) (stack : List (List UInt8)) : Prop :=
  TopTrue false stack ∧ inputs.length ≤ 1000 ∧ (∀ x ∈ inputs, x.length ≤ 520) ∧
    Clean ((run { ctx with
        script := script, sigVersion := .tapscript,
        checker := spend.signatureChecker (annex? witness) (some (tapleafHash 0xc0 script)) }
      script (.initial inputs (witnessSerializedSize witness + 50))).map (·.stack))

/-- The rule for the script path. -/
theorem verifyTaproot_tapscript (split : (stripAnnex witness).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = none) (same : ctx.flags = flags) :
    verifyTaproot flags spend witness key = .ok () ↔
      inputs.length ≤ 1000 ∧ (∀ x ∈ inputs, x.length ≤ 520) ∧ Clean ((run { ctx with
        script := script, sigVersion := .tapscript,
        checker := spend.signatureChecker (annex? witness) (some (tapleafHash 0xc0 script)) }
      script (.initial inputs (witnessSerializedSize witness + 50))).map (·.stack)) := by
  unfold earlyVerdict at early
  unfold verifyTaproot
  simp only [split]
  by_cases commit : Taproot.verifyScriptPath key control script = true
  swap
  · rw [ite_eq_right commit] at early
    cases early
  rw [ite_eq_left commit] at early
  obtain ⟨cb, parsed, -⟩ := Taproot.commits_parses commit
  have version : cb.leafVersion = control.headD 0 &&& 0xfe := by
    obtain ⟨n, small, size⟩ :=
      (Taproot.ControlBlock.parse_isSome_iff control).mp (by rw [parsed]; rfl)
    rw [ISA.Taproot.parse_block size small] at parsed
    exact congrArg (·.leafVersion) (Option.some.inj parsed).symm
  by_cases tap : control.headD 0 &&& 0xfe = 0xc0
  swap
  · rw [ite_eq_right tap] at early
    cases early
  rw [ite_eq_left tap] at early
  simp only [parsed, commit, Bool.not_true, Bool.false_eq_true, ite_false, version,
    tapscriptLeafVersion, tap, ite_true]
  have scan : OpSuccessScan.scan script = .exhausted := by
    revert early
    cases OpSuccessScan.scan script <;> simp
  unfold executeWitnessScript
  rw [ite_eq_right (by simp [scan]), ite_eq_right (by simp [scan])]
  by_cases few : inputs.length ≤ 1000
  swap
  · rw [ite_eq_left (by simpa using few)]
    exact ⟨nofun, fun h => absurd h.1 few⟩
  rw [ite_eq_right (by simpa using few)]
  by_cases small : ∀ x ∈ inputs, x.length ≤ 520
  swap
  · rw [ite_eq_left (by simpa using small)]
    exact ⟨nofun, fun h => absurd h.2.1 small⟩
  rw [ite_eq_right (by simpa using small)]
  unfold eval evalState
  rw [ite_eq_right (by simp [SigVersion.isPreTapscript]), ← same]
  cases run _ script (.initial inputs (witnessSerializedSize witness + 50)) with
  | error e => simp [Clean, Except.map]
  | ok st =>
    simp only [Except.map, Clean, TopTrue]
    rcases st.stack with _ | ⟨top, _ | ⟨next, rest⟩⟩
    · simp
    · by_cases yes : castToBool top = true
      · simpa [yes, few] using small
      · simp [yes]
    · simp

/-- The locking script leaves the output key on top. -/
theorem run_outputKey (size : key.length = 32) (checker : SignatureChecker) :
    ∃ st, run ⟨flags, .base, checker, 0x51 :: 0x20 :: key⟩ (0x51 :: 0x20 :: key) (.initial [] 0) =
      .ok st ∧ ∃ tail, st.stack = key :: tail := by
  have ran := eval_witnessProgramScript flags checker (op := 0x51) (program := key) (by decide)
    (by decide) (by omega)
  rw [show UInt8.ofNat key.length = 0x20 by rw [size]; rfl] at ran
  unfold eval evalState at ran
  rw [ite_eq_right (by simp [size])] at ran
  cases result : run ⟨flags, .base, checker, 0x51 :: 0x20 :: key⟩ (0x51 :: 0x20 :: key)
      (.initial [] 0) with
  | error e => rw [result] at ran; cases ran
  | ok st =>
    rw [result] at ran
    exact ⟨st, rfl, _, Except.ok.inj ran⟩

/-- The rule for an output with a Taproot key and an empty input script. -/
theorem tapscript_rule (split : (stripAnnex witness).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = none) (size : key.length = 32)
    (segwit : ctx.flags.witness = true) (taproot : ctx.flags.taproot = true) :
    verifyScript ctx.flags spend [] (0x51 :: 0x20 :: key) witness = .ok () ↔
      TapRule ctx spend witness inputs script (key :: stack) := by
  by_cases yes : castToBool key = true
  · rw [verifyScript_eq_verifyTaproot segwit taproot _ size yes,
      verifyTaproot_tapscript (ctx := ctx) split early rfl]
    exact ⟨fun h => ⟨⟨yes, nofun⟩, h⟩, fun h => h.2⟩
  refine ⟨fun ok => absurd ?_ yes, fun rule => absurd rule.1.1 yes⟩
  have ran := eval_witnessProgramScript ctx.flags (spend.signatureChecker none none) (op := 0x51)
    (program := key) (by decide) (by decide) (by omega)
  rw [show UInt8.ofNat key.length = 0x20 by rw [size]; rfl] at ran
  unfold verifyScript verifyLegacyStacks at ok
  simp [Interpreter.eval_nil, ran, yes, bind, Except.bind] at ok

end BtcLean.Impl.ISA.Loop
