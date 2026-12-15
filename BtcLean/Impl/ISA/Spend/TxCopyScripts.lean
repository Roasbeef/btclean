import BtcLean.Impl.ISA.Spend.TxCopyView
import BtcLean.Impl.ISA.Spend.TxBuffers

/-!
  # In-place updates of copied transaction inputs

  Each slot points to a separate 96-byte copy. Two independent counters
  describe the completed script and sequence passes. The selected script
  may occupy four bytes while retaining its original capacity of 25.

  Checked claims:
  * The completed copy starts both passes with the original outpoints
    and sequences in order.
  * Writes outside the table and the records preserve both passes.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The copied input record at position `j` starts at this address. -/
def row (j : Nat) : Word := inputRows + word (96 * j)

/-- The selected slot carries the measured script and its capacity.
Every other processed slot has a nil script header. -/
def SigningHeader (m : Memory) (j i : Nat) (ptr : Word) (len : Nat) : Prop :=
  readLE m (row j + 40) 8 = (if j = i then ptr else 0) ∧
  readLE m (row j + 48) 8 = (if j = i then word len else 0) ∧
  readLE m (row j + 56) 8 = (if j = i then 25 else 0)

/-- The first `scripts` records have updated script headers and the
first `sequences` records have had their unsigned sequences zeroed. -/
structure InputPass (m : Memory) (body : TxBody) (i : Nat) (ptr : Word)
    (len scripts sequences : Nat) : Prop where
  /-- The original input count fits the reserved table and records. -/
  count : body.inputs.val.length ≤ 2 ^ 15
  /-- Each slot addresses its own row in the copied array. -/
  slot : ∀ j, j < body.inputs.val.length →
    readLE m (inputTable + word (8 * j)) 8 = row j
  /-- Every previous transaction identifier retains its byte order. -/
  id : ∀ j (hj : j < body.inputs.val.length) k
      (hk : k < body.inputs.val[j].prevout.txid.val.length),
    m (row j + word k) = body.inputs.val[j].prevout.txid.val[k].toBitVec
  /-- Each row retains the original output number. -/
  vout : ∀ j (hj : j < body.inputs.val.length),
    (readLE m (row j + 32) 4).truncate 32 = body.inputs.val[j].prevout.vout.toBitVec
  /-- Completed script headers reflect the selected position. -/
  script : ∀ j, j < body.inputs.val.length → j < scripts → SigningHeader m j i ptr len
  /-- The sequence pass leaves the selected sequence intact. -/
  sequence : ∀ j (hj : j < body.inputs.val.length),
    (readLE m (row j + 88) 4).truncate 32 =
      (if j < sequences ∧ j ≠ i then (0 : UInt32) else body.inputs.val[j].sequence).toBitVec

variable {source m dest : Memory} {body : TxBody} {i len n k w : Nat}
  {base ptr a : Word}

/-- A completed copied input array begins both passes in the original order. -/
theorem Prefix.beginInputs
    (copy : Prefix source (TxFixture.inputPtr i) inputTable inputRows 96 body.inputs.val.length m)
    (tx : TxFixture.BodyAt source base i body) (ptr : Word) (len : Nat) :
    InputPass m body i ptr len 0 0 := by
  refine ⟨tx.limits.inputs, fun j hj => (copy j hj).1, ?_, ?_, ?_, ?_⟩
  · exact fun j hj => (copy.input tx hj hj).2.1
  · exact fun j hj => (copy.input tx hj hj).2.2.1
  · exact fun j _ h => False.elim (Nat.not_lt_zero j h)
  intro j hj
  rw [ite_eq_right (fun h => Nat.not_lt_zero j h.1)]
  exact (copy.input tx hj hj).2.2.2.2.2.2.2

/-- A write disjoint from the slice header preserves its three words. -/
theorem SigningHeader.after {j : Nat} (header : SigningHeader m j i ptr len)
    (frame : Framed m dest a w) (safe : DisjointRead a w (row j + 40) 24) :
    SigningHeader dest j i ptr len := by
  have f := fun (d : Nat) (h : d + 8 ≤ 24) => frame _ _ (safe.field d 8 h)
  have first := f 0 (by decide)
  have second := f 8 (by decide)
  have third := f 16 (by decide)
  rw [BitVec.add_zero] at first
  rw [BitVec.add_assoc, show (40 : Word) + BitVec.ofNat 64 8 = 48 by decide] at second
  rw [BitVec.add_assoc, show (40 : Word) + BitVec.ofNat 64 16 = 56 by decide] at third
  exact ⟨first.trans header.1, second.trans header.2.1, third.trans header.2.2⟩

/-- A frame outside both arrays preserves every partial input edit. -/
theorem InputPass.after (pass : InputPass m body i ptr len n k)
    (frame : Framed m dest a w)
    (slots : DisjointRead a w inputTable (8 * body.inputs.val.length))
    (entries : DisjointRead a w inputRows (96 * body.inputs.val.length)) :
    InputPass dest body i ptr len n k := by
  have clear (j : Nat) (hj : j < body.inputs.val.length) :
      DisjointRead a w (row j) 96 :=
    entries.field _ _ (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 96 hj)
  refine ⟨pass.count, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (frame _ _ (slots.field (8 * j) 8
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hj))).trans (pass.slot j hj)
  · intro j hj b hb
    have lt := hb.trans_le (body.inputs.val[j].prevout.txid.property.le.trans (by decide : 32 ≤ 96))
    exact (frame.byte (clear j hj) lt).trans (pass.id j hj b hb)
  · intro j hj
    exact (congrArg (BitVec.truncate 32) (frame _ _ ((clear j hj).field 32 4
      (by decide)))).trans (pass.vout j hj)
  · exact fun j hj h => (pass.script j hj h).after frame ((clear j hj).field 40 24 (by decide))
  intro j hj
  exact (congrArg (BitVec.truncate 32) (frame _ _ ((clear j hj).field 88 4
    (by decide)))).trans (pass.sequence j hj)

end BtcLean.Impl.ISA.Spend.TxCopy
