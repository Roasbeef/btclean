import BtcLean.Impl.ISA.RV64.EngineWitnessStripEnter
import BtcLean.Impl.ISA.RV64.EngineWitnessStripWalk

/-!
  # The returned separator-free slice in the RV64 signing helper

  Checked claims:
  * Prepending the filter call and tokenizer initialization gives a
    single checked return to the signing helper with its outer link.
  * The returned slice agrees byte for byte with the independent
    legacy separator filter.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

/-- The signing routine's original verifier link survives the filter,
including its argument spills on the far side of the link. -/
theorem StripReturned.saved (exit : StripReturned ptr code v s)
    (cut : SigningCut u v 116) (entry : LegacyHashAt m body i h bytes method j t u) :
    readLE s.mem signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76 := by
  rw [exit.frame.2, cut.mem, signingSaved, show signingSP + 0 = signingSP by decide]
  repeat' first
    | rw [Scan.read_eight]
    | rw [DisjointRead.read_store]
    | exact separate (by decide) (by decide) (by decide)
  exact entry.link

/-- For any separator-free script, the reached call, setup, each
published token and the actual RET give the unchanged signing slice. -/
theorem StripCall.returned (call : StripCall v a code)
    (path : CheckedTrace permissions a s) (frame : StripFrame a.mem s.mem)
    (ready : StripAt (a.regs 10) code 0 s) (tokens : SeparatorFree code 0) :
    ∃ t, StripWalk (a.regs 10) code 0 s t ∧ StripReturned (a.regs 10) code v t ∧
      ShaReply.argument t.mem (t.regs 10) (t.regs 11) =
        Script.Sighash.removeCodeSeparators code := by
  obtain ⟨t, walk⟩ := ready.walk tokens
  have before : StripFrame v.mem s.mem := by rw [← call.mem]; exact frame
  have exit := walk.returned.prepend (call.trace.trans path) before
  have unchanged := tokens.unchanged
  rw [List.drop_zero] at unchanged
  exact ⟨t, walk, exit, exit.readback.trans unchanged.symm⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
