import BtcLean.Impl.ISA.Core.LegacyRecords

/-!
  # Core input and output reads at an arbitrary array index

  A record needs its own pointer and its own script length. The
  vout and sequence are unsigned four-byte fields. Output amounts
  use all eight bytes, including the high bit.

  Checked claims:
  * Reading a CTxIn recovers every outpoint byte, sequence and script object.
  * Reading a CTxOut recovers the amount and script object.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- The input contains the original outpoint and sequence, with an
external prevector of the specified length and capacity. -/
def InputAt (m : Memory) (p ptr : Word) (x : TxIn) : Prop :=
  (∀ j (hj : j < x.prevout.txid.val.length),
      m (p + word j) = x.prevout.txid.val[j].toBitVec) ∧
  readLE m (p + 32) 4 = x.prevout.vout.toBitVec.zeroExtend 64 ∧
  readLE m (p + 72) 4 = x.sequence.toBitVec.zeroExtend 64 ∧
  Storage m (p + 40) ptr x.scriptSig.code.val.length ∧
  readLE m (p + 40 + 8) 4 = word (reserve x.scriptSig.code.val.length)

/-- The output contains the original 64-bit amount and the external
prevector for its locking program. -/
def OutputAt (m : Memory) (p ptr : Word) (x : TxOut) : Prop :=
  readLE m p 8 = x.value.toBitVec ∧
  Storage m (p + 8) ptr x.scriptPubKey.code.val.length ∧
  readLE m (p + 8 + 8) 4 = word (reserve x.scriptPubKey.code.val.length)

variable {m : Memory} {p ptr : Word}

private theorem uint {v : BitVec 32} (h : Field m p 4 (v.zeroExtend 64)) :
    readLE m p 4 = v.zeroExtend 64 := by
  rw [h.read4]
  simp

/-- The bytes of an input record give the outpoint, sequence and
external script storage at the Core offsets. -/
theorem inputAt {x : TxIn} (bound : x.scriptSig.code.val.length < 2 ^ 31)
    (bytes : ∀ j, j < 104 → m (p + word j) = inputByte ptr x j) :
    InputAt m p ptr x := by
  refine ⟨?_, uint ?_, uint ?_, objectAt bound ?_⟩
  · intro j hj
    have hj' := hj
    rw [x.prevout.txid.property] at hj'
    rw [bytes j (by omega), inputByte, dite_eq_left hj']
  · intro j hj
    rw [show (32 : Word) = word 32 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      bytes _ (by omega), inputByte, dite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
    rfl
  · intro j hj
    rw [show (72 : Word) = word 72 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      bytes _ (by omega), inputByte, dite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
    rfl
  · intro j hj
    rw [show (40 : Word) = word 40 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      bytes _ (by omega), inputByte, dite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The output record supplies both the full amount and the matching
external script object. -/
theorem outputAt {x : TxOut} (bound : x.scriptPubKey.code.val.length < 2 ^ 31)
    (bytes : ∀ j, j < 40 → m (p + word j) = outputByte ptr x j) :
    OutputAt m p ptr x := by
  refine ⟨Field.read8 ?_, objectAt bound ?_⟩
  · intro j hj
    rw [bytes _ (by omega), outputByte, ite_eq_left hj]
    rfl
  · intro j hj
    rw [show (8 : Word) = word 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      bytes _ (by omega), outputByte, ite_eq_right (by omega), Nat.add_sub_cancel_left]

end BtcLean.Impl.ISA.Core.Legacy
