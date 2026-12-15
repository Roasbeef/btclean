import BtcLean.Impl.ISA.RV64.EngineWitnessPatternSource

/-!
  # The RV64 runtime byte move

  The modeled leaf copies from the incoming memory at the three
  actual register arguments. No interpretation of a script or
  signature enters the service.

  Checked claims:
  * The move preserves every byte outside the payload destination.
  * The header followed by the copied bytes equals the complete
    push in the independent Script definition.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

/-- Only a request at the linked memmove entry with this encoder's
return link and a bounded byte count receives the modeled move. -/
def patternMoveReply (w : State) : Option State :=
  if w.pc = btcdRV64MemmoveBase ∧ w.regs 1 = btcdRV64PushEncodingBase + 300 ∧
      w.regs 2 = patternSP ∧ w.regs 27 = 0x6000 ∧ (w.regs 12).toNat ≤ 520 then
    some (resume w 0xdead (LegacyBuffer.move w.mem (w.regs 10) (w.regs 11) (w.regs 12)))
  else none

/-- The runtime returns to the encoder with the concatenated
header and payload and leaves every other byte intact. -/
structure PatternCopy (bytes : List UInt8) (w y : State) : Prop where
  /-- The actual arguments satisfy the required memory permissions. -/
  input : PatternSource bytes w
  /-- The concrete service returns this state at the reached call. -/
  reply : patternMoveReply w = some y
  /-- Execution resumes at the first load of the output header. -/
  pc : y.pc = btcdRV64PushEncodingBase + 300
  /-- The callee has restored the caller's stack and goroutine. -/
  caller : y.regs 2 = patternSP ∧ y.regs 27 = 0x6000
  /-- Every write lies within the requested destination. -/
  frame : Framed w.mem y.mem (w.regs 10) bytes.length
  /-- The entire independent push is now materialized in the new buffer. -/
  output : ∀ i (hi : i < (Script.pushEncoding bytes).length),
    y.mem (patternPtr + word i) = (Script.pushEncoding bytes)[i].toBitVec

/-- The concrete move applied at this reached site appends exactly
the selected source bytes without reading from the new output. -/
theorem PatternMove.copy (move : PatternMove j bytes v w) (input : PatternSource bytes w)
    (limit : bytes.length ≤ 520) : ∃ y, PatternCopy bytes w y := by
  refine ⟨resume w 0xdead (LegacyBuffer.move w.mem (w.regs 10) (w.regs 11) (w.regs 12)),
    input, ?_, move.link, move.caller, ?_, ?_⟩
  · exact ite_eq_left ⟨move.pc, move.link, move.caller.1, move.caller.2,
      input.count.trans_le limit⟩
  · exact input.count ▸ LegacyBuffer.move_frame w.mem (w.regs 10) (w.regs 11) (w.regs 12)
  · have small := signatureTotal limit
    rw [signaturePush limit, List.length_append] at small
    rw [signaturePush limit]
    simp only [resume, move.args.1]
    exact LegacyBuffer.move_append input.header input.source input.count (by omega)

/-- No caller word or original byte changes during this append. -/
theorem PatternCopy.bounded (copy : PatternCopy bytes w y) (move : PatternMove j bytes v w)
    (limit : bytes.length ≤ 520) : Framed w.mem y.mem patternPtr 523 := by
  have small := signatureTotal limit
  rw [signaturePush limit, List.length_append] at small
  have frame := copy.frame
  rw [move.args.1] at frame
  exact fun a k gap => frame _ _ (gap.storeField _ _ small)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
