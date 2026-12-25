import BtcLean.Impl.ISA.LoopTapRule
import BtcLean.Impl.ISA.Spend.TaprootKeyRule

/-!
  # The rule for Taproot spends that run no script

  This module does not depend on the architecture.

  Checked claims:
  * `verifyScript_taproot`: with an empty input script `verifyScript` accepts exactly if the
    output key is true as a stack item and the Taproot rule accepts.
  * `verifyTaproot_key`: for a key path spend the Taproot rule is the signature check.
  * `verifyTaproot_nil`: the Taproot rule needs a witness.
  * `stripped_nil`: a witness that is only an annex has no annex.
  * `early_parses`: if the rule runs a tapscript, then the tapscript parses.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Impl.ISA.Spend (KeyWitness)

variable {flags : Flags} {spend : SpendContext} {witness : List (List UInt8)}
  {key sig : List UInt8}

/-- The rule for an output with a Taproot key and an empty input script. -/
theorem verifyScript_taproot (size : key.length = 32) (segwit : flags.witness = true)
    (taproot : flags.taproot = true) :
    verifyScript flags spend [] (0x51 :: 0x20 :: key) witness = .ok () ↔
      castToBool key = true ∧ verifyTaproot flags spend witness key = .ok () := by
  by_cases yes : castToBool key = true
  · rw [verifyScript_eq_verifyTaproot segwit taproot _ size yes]
    exact ⟨fun h => ⟨yes, h⟩, And.right⟩
  refine ⟨fun ok => absurd ?_ yes, fun rule => absurd rule.1 yes⟩
  have ran := eval_witnessProgramScript flags (spend.signatureChecker none none) (op := 0x51)
    (program := key) (by decide) (by decide) (by omega)
  rw [show UInt8.ofNat key.length = 0x20 by rw [size]; rfl] at ran
  unfold verifyScript verifyLegacyStacks at ok
  simp [Interpreter.eval_nil, ran, yes, bind, Except.bind] at ok

/-- A key path spend needs a valid signature. -/
theorem verifyTaproot_key (shape : KeyWitness witness sig) :
    verifyTaproot flags spend witness key = .ok () ↔
      spend.checkSchnorrSignature (annex? witness) none sig key = .ok () := by
  have strip : (stripAnnex witness).reverse = [sig] := by
    rcases shape with rfl | ⟨a, rfl, some_⟩
    · rw [Taproot.stripAnnex_of_annex?_eq_none
        (Taproot.annex?_eq_none_of_length_lt_two (by simp))]
      rfl
    · rw [Taproot.stripAnnex_of_annex?_eq_some some_]
      rfl
  simp only [verifyTaproot, strip]

/-- Without a witness the rule rejects. -/
theorem verifyTaproot_nil : ¬verifyTaproot flags spend [] key = .ok () := by
  simp [verifyTaproot, stripAnnex, annex?]

/-- Without its annex the witness is empty only if it was empty before. -/
theorem stripped_nil (none' : stripAnnex witness = []) : witness = [] := by
  unfold stripAnnex at none'
  split at none'
  · next some' =>
    obtain ⟨a, found⟩ := Option.isSome_iff_exists.mp some'
    have two := ((Taproot.annex?_eq_some_iff witness a).mp found).1
    have := congrArg List.length none'
    rw [List.length_dropLast, List.length_nil] at this
    omega
  · exact none'

/-- The rule runs only scripts that parse. -/
theorem early_parses {control script : List UInt8}
    (early : Spend.earlyVerdict key control script = none) : Spend.Parses script := by
  unfold Spend.earlyVerdict at early
  split at early <;> [skip; cases early]
  split at early <;> [skip; cases early]
  cases scan : OpSuccessScan.scan script <;> rw [scan] at early <;> cases early
  by_contra bad
  have := Spend.scan_malformed (by simp [Scan.found, scan]) bad
  rw [scan] at this
  cases this

end BtcLean.Impl.ISA.Loop
