import BtcLean.Impl.ISA.RV64.EngineWitnessPatternMove

/-!
  # The two buffers at the RV64 move call

  Checked claims:
  * The original signature bytes are still readable.
  * The complete destination range lies inside the allocation,
    immediately after the checked push header.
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

/-- The measured arguments name a readable source and writable
destination for the full payload after the checked header. -/
structure PatternSource (bytes : List UInt8) (w : State) : Prop where
  /-- The count is exactly the original payload length. -/
  count : (w.regs 12).toNat = bytes.length
  /-- Every byte in the source is readable. -/
  read : Span permissions.readable (w.regs 11) (w.regs 12).toNat
  /-- The destination lies within the newly allocated slice. -/
  write : Span permissions.writable (w.regs 10) (w.regs 12).toNat
  /-- The header bytes survived the argument spills. -/
  header : ∀ i (hi : i < (signatureHeader bytes).length),
    w.mem (patternPtr + word i) = (signatureHeader bytes)[i].toBitVec
  /-- Each source byte is still the one from the complete signature. -/
  source : ∀ i (hi : i < bytes.length), w.mem (w.regs 11 + word i) = bytes[i].toBitVec

/-- Every argument of the actual append derives from the first push
of the selected input, including the signature's final method byte. -/
theorem PatternMove.source (move : PatternMove j signature.data v w)
    (call : RemovalCall m h signature t x j) (start : PatternCall j k)
    (ask : PatternRequest signature.data k l)
    (alloc : PatternAllocation scratch signature.data l u)
    (fill : PatternFilled j signature.data u v) : PatternSource signature.data w := by
  have limit := fill.limit
  have count : (w.regs 12).toNat = signature.data.length := by
    rw [move.args.2.2, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨count, ?_, ?_, ?_, ?_⟩
  · rw [count, move.args.2.1]
    exact call.input.2.1.access
  · rw [count, move.args.1]
    exact alloc.fresh.2.1.field _ _ (by rw [signaturePush limit, List.length_append])
  · intro i hi
    have small : i < 3 := by
      rw [signatureHeader_length limit] at hi
      split_ifs at hi <;> omega
    rw [move.mem, patternResult_frame.byte
      (separate (by decide) (by decide) (by decide)) small, fill.mem]
    exact patternHeader_bytes limit i hi
  · intro i hi
    have held := start.kept.trans
      (ask.kept.trans (alloc.kept.trans (fill.kept.trans move.kept)))
    rw [move.args.2.1]
    exact (held.byte call.input.2.1.backing call.input.2.1.outside hi).trans
      (call.input.2.2.1 i hi)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
