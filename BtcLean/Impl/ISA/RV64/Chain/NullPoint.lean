import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # The null outpoint in memory

  The null outpoint has a hash of 32 zero bytes and a number with all bits set. The
  compiled code looks for the first nonzero byte of the hash and then compares the
  number with `-1`.

  Checked claims:
  * `null_iff`: the bytes of an input show whether it spends the null outpoint.
  * `all_ones`: the comparison with `-1` is the right one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte)
open BtcLean.Impl.ISA.Symbolic

variable {p : Permissions} {b : Word} {m : Memory}

/-- All 32 bytes are zero. -/
def ZeroHash (m : Memory) (b : Word) : Prop :=
  ∀ i < 32, readLE m (b + BitVec.ofNat 64 i) 1 = 0#64

/-- All 32 bytes are zero and the number behind them has all bits set. -/
def NullPoint (m : Memory) (b : Word) : Prop :=
  ZeroHash m b ∧ readLE m (b + 32#64) 4 = 4294967295#64

/-- The code extends the sign of the number and compares it with `-1`. -/
theorem all_ones (m : Memory) (a : Word) :
    ((readLE m a 4).setWidth 32).signExtend 64 = 18446744073709551615#64 ↔
      readLE m a 4 = 4294967295#64 := by
  have clip := clip_four m a
  generalize readLE m a 4 = v at clip ⊢
  constructor
  · intro eq
    have eq := congrArg BitVec.toInt eq
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond,
      show (18446744073709551615#64).toInt = -1 from rfl] at eq
    have := (v.setWidth 32).isLt
    have clip := congrArg BitVec.toNat clip
    rw [BitVec.toNat_setWidth_of_le (by decide)] at clip
    apply BitVec.eq_of_toNat_eq
    rw [← clip]
    change _ = 4294967295
    split at eq <;> omega
  · rintro rfl
    rfl

private theorem zero_bytes : (0 : Hash256).bytes = List.replicate 32 0 := by decide

/-- The bytes of an input show whether it spends the null outpoint. -/
theorem null_iff {x : TxIn} (h : InputAt p b x m) :
    NullPoint m b ↔ x.prevout = OutPoint.null := by
  have size := x.prevout.txid.length_val
  have byte (i : Nat) (lt : i < x.prevout.txid.1.length) :
      readLE m (b + BitVec.ofNat 64 i) 1 = x.prevout.txid.1[i].toBitVec.setWidth 64 := by
    rw [readByte]
    exact congrArg (BitVec.setWidth 64) (h.txid i lt)
  have hash : ZeroHash m b ↔ x.prevout.txid = 0 := by
    rw [← Subtype.val_inj, show (0 : Hash256).1 = List.replicate 32 0 from zero_bytes,
      List.eq_replicate_iff, and_iff_right size]
    constructor
    · intro all y mem
      obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
      have eq := (byte i lt).symm.trans (all i (size ▸ lt))
      rw [← UInt8.toBitVec_inj]
      generalize x.prevout.txid.1[i] = y at eq ⊢
      change y.toBitVec = 0#8
      bv_omega
    · intro all i lt
      rw [byte i (lt_of_lt_of_eq lt size.symm), all _ (List.getElem_mem _)]
      rfl
  have number : readLE m (b + 32#64) 4 = 4294967295#64 ↔ x.prevout.vout = 0xffffffff := by
    rw [h.vout, ← UInt32.toBitVec_inj]
    generalize x.prevout.vout.toBitVec = z
    change _ ↔ z = 4294967295#32
    constructor <;> intro eq <;> bv_omega
  rw [NullPoint, hash, number, OutPoint.null]
  constructor
  · rintro ⟨one, two⟩
    rw [← one, ← two]
  · intro eq
    rw [eq]
    exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Chain
