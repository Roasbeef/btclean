import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBodyCall

/-!
  # RV64 serializer preservation through both scoped calls

  Checked claims:
  * Only the local flag through the closure pointer can change after allocation.
  * All earlier upper memory outside the new buffer survives from encoder entry.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer channel)

/-- The encoder can only write its frame, argument slots and private
stack, plus the eight bytes returned by the allocator. -/
def BodyFrame (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead 0x7000 (serializerSP.toNat - 0x7000 + 200) a n →
    DisjointRead buffer 8 a n → readLE heap a n = readLE m a n

/-- After the allocator returns, only the local flag through
the last local pointer can change before body entry. -/
theorem BodyCall.frame (call : BodyCall b d) :
    Framed b.mem d.mem (serializerSP + 71) 89 := by
  rw [call.mem]
  exact serializerArmed_frame

/-- The complete effect from the original encoder entry preserves
all reads outside the stack interval and fallback allocation. -/
theorem BodyCall.fromEncoder (call : BodyCall b d) (ask : ReceiveCall g k)
    (state : ScratchAt method k b) : BodyFrame g.mem d.mem := by
  intro x n stack fresh
  have saved : DisjointRead serializerSP 200 x n :=
    stack.storeField (serializerSP.toNat - 0x7000) _ (by decide)
  rw [call.frame x n (saved.storeField 71 89 (by decide))]
  exact (state.frame x n (stack.storeField 0 _ (by decide)) fresh).trans (ask.frame x n saved)

/-- All array records and their pointer tables lie above both effects. -/
theorem BodyFrame.low (held : BodyFrame m heap) :
    Framed m heap 0x7000 (0x4070000 - 0x7000) := by
  intro a n gap
  exact held a n (gap.storeField 0 _ (by decide))
    (gap.storeField (buffer.toNat - 0x7000) _ (by decide))

/-- Each read between the encoder's argument area and the fresh
allocation retains its original value. -/
theorem BodyFrame.read (held : BodyFrame m heap) {a : Word} {n : Nat}
    (lo : serializerSP.toNat + 200 ≤ a.toNat) (hi : a.toNat + n ≤ buffer.toNat) :
    readLE heap a n = readLE m a n := by
  have first : (0x7000 : Word).toNat + (serializerSP.toNat - 0x7000 + 200) =
      serializerSP.toNat + 200 := by decide
  have last := buffer.isLt
  exact held a n (separate (by decide) (by omega) (.inl (by omega)))
    (separate (by decide) (by omega) (.inr hi))

/-- Each byte in an unchanged upper span is preserved. -/
theorem BodyFrame.byte (held : BodyFrame m heap) {a : Word} {n : Nat}
    (lo : serializerSP.toNat + 200 ≤ a.toNat) (hi : a.toNat + n ≤ buffer.toNat)
    {j : Nat} (hj : j < n) : heap (a + word j) = m (a + word j) := by
  have last := buffer.isLt
  have width : (word j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have pos : (a + word j).toNat = a.toNat + (word j).toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have equal := held.read (a := a + word j) (n := 1) (by omega) (by omega)
  rw [readByte, readByte] at equal
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) equal

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
