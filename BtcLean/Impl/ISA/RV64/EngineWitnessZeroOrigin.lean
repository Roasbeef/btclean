import BtcLean.Impl.ISA.RV64.EngineWitnessZeroStore

/-!
  # The RV64 caller after the direct key check

  Only the depth and private handler frames change during the two pops
  and key check. The previous Step frame and engine make the same reads.

  Checked claims:
  * The empty stack, dispatcher, legacy fields and selected transaction survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {op : UInt8} {sig h : List UInt8} {key : Script.Token} {m heap : Memory}
  {a s t u v w e f z : State} {i count : Nat} {flags : Script.Flags}

/-- The direct encoding check leaves the original engine fields, empty
stack and caller links available to CHECKSIG's stack update. -/
theorem ZeroEncodingCall.origin {init : Nat → Word}
    (entry : ZeroEncodingCall sig op key s t)
    (pops : CheckSigPopped sig ⟨op, []⟩ key a s)
    (call : CheckSigCallFrom m init sig h ⟨op, []⟩ key z a)
    (back : EmptyEncodingBack t e)
    (wordAt : readLE s.mem (window 0 + 0) 4 = btcdFlagArgument flags) :
    SigOrigin a e (btcdFlagArgument flags) := by
  have keep := (entry.held pops back).1
  have higher := pops.higher keep
  have frame := call.2.1.2.2
  have input := frame.header
  refine ⟨pops.kept.trans keep.kept, higher, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [keep.read _ _ (by decide) (by decide), pops.dispatch, frame.links.1]
  · exact (higher.read _ _ (by decide) (by decide) (by decide)).trans input.1
  · exact (keep.read _ _ (by decide) (by decide)).trans pops.emptyDepth
  · exact (higher.read _ _ (by decide) (by decide) (by decide)).trans input.2.2
  · exact (higher.read _ _ (by decide) (by decide) (by decide)).trans frame.fields.2.2.1
  exact (keep.read _ _ (by decide) (by decide)).trans (by simpa using wordAt)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
