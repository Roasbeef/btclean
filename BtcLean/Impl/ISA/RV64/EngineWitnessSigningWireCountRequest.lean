import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireCountSend

/-!
  # The RV64 count slice readback

  Checked claims:
  * Each payload fits the allocation and is the measured CompactSize encoding.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- Each width sends exactly the independent CompactSize encoding. -/
theorem wireCountArgument (m : Memory) (hi : n < 2 ^ 32) :
    ShaReply.argument (wireCountBytes m n) buffer (wireCountSize n) =
      CompactSize.encode (UInt64.ofNat n) := by
  unfold wireCountBytes wireCountSize
  split
  · exact compactArgument _ _ (by assumption)
  exact compactWideArgument _ _ (by omega) hi

/-- All three measured lengths fit within five bytes. -/
theorem wireCountSize_bound (n : Nat) : (wireCountSize n).toNat ≤ 5 := by
  unfold wireCountSize
  split
  · exact (compactLength_bound _).2.trans (by decide)
  decide

/-- The live receiver, capacity and actual bytes discharge the
streaming primitive's request for the complete count. -/
theorem WireCountSend.request (sent : WireCountSend sp link n s t)
    (entry : WireCountEntry sp link n s) (ready : WireWriter t.mem prior)
    (fits : prior.length + 5 < 2 ^ 64) :
    ShaWriteRequest (wireCountLink n) prior (CompactSize.encode (UInt64.ofNat n)) t := by
  obtain ⟨lo, hi, align⟩ := entry.room
  have high := hi.trans (by decide : serializerSP.toNat ≤ 0x9000)
  obtain ⟨receiver, addr, len, cap⟩ := sent.args
  have width := wireCountSize_bound n
  refine ready.request sent.pc.1 sent.ret sent.caller.1 sent.caller.2 align lo
    (by omega) receiver ?_ ?_ ?_ ?_ ?_ ?_
  · rw [addr, len]
    exact readable ((Nat.add_le_add_left width _).trans (by decide))
  · rw [len, cap]; exact width.trans (by decide)
  · rw [addr]; decide
  · rw [addr, len]
    exact separate (by decide) ((Nat.add_le_add_left width _).trans (by decide))
      (.inl (by decide))
  · rw [sent.mem, addr, len]; exact wireCountArgument _ entry.count.2.2
  rw [← wireCountArgument t.mem entry.count.2.2, ShaReply.argument, List.length_ofFn]
  exact lt_of_le_of_lt (Nat.add_le_add_left width _) fits

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
