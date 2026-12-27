import BtcLean.Impl.ISA.Core.LegacyImage
import BtcLean.Impl.ISA.Core.LegacyObject

/-!
  # The loaded transaction as an object of the caller

  The signature check states what it needs from the caller's transaction as a
  record of fields and ranges. The concrete legacy image provides all of it
  for any transaction within the block weight.

  Checked claims:
  * Every input and output record and every locking script lies in the
    reserved transaction area.
  * The records hold the fields of the original transaction.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {body : TxBody} {i : Nat} {coin : Coin} {ok : Word → Prop}
  {z : Word × Nat} {sp : Word}

private theorem place (base : Word) (width j count : Nat) (hj : j < count)
    (fit : base.toNat + width * count ≤ 2 ^ 63) :
    (entry base width j).toNat = base.toNat + width * j ∧
      width * j + width ≤ width * count := by
  have step : width * (j + 1) ≤ width * count := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at step
  refine ⟨?_, step⟩
  rw [entry, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The legacy image meets the signature check's conditions on the
transaction if the caller holds the reserved area. -/
theorem Object.loaded (h : Installed m (parts body i coin)) (limits : Spend.TxLimits body)
    (held : ∀ (a : Word) (n : Nat), 0x2400000 ≤ a.toNat → a.toNat + n ≤ 0x3500000 →
      Foreign ok z sp a n) :
    Object ok z sp m transaction body := by
  have view := bodyAt h limits
  have sizes := view.toHeaderAt.sizes limits
  have ni := limits.inputs
  have no := limits.outputs
  have ibase : (0x2500000 : Word).toNat = 0x2500000 := rfl
  have obase : (0x2900000 : Word).toNat = 0x2900000 := rfl
  refine ⟨held _ _ (by decide) (by decide), ?_, ?_, sizes.1, ni, sizes.2, no, ?_, ?_⟩
  · erw [view.version]
    simp
  · erw [view.lockTime]
    simp
  · intro j x get
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp get
    obtain ⟨loc, step⟩ := place 0x2500000 104 j _ hj (by omega)
    obtain ⟨⟨txid, vout, sequence, _⟩, _⟩ := view.input j hj
    rw [view.inputStart]
    change InputRow ok z sp m (entry 0x2500000 104 j) _
    refine ⟨held _ _ (by omega) (by omega), ?_, ?_, ?_⟩
    · exact ShaReply.reads (by rw [Hash256.bytes, (body.inputs.val[j]).prevout.txid.property])
        (by rw [Hash256.bytes, (body.inputs.val[j]).prevout.txid.property]; decide) txid
    · erw [vout]
      simp
    · erw [sequence]
      simp
  intro j x get
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp get
  obtain ⟨loc, step⟩ := place 0x2900000 40 j _ hj (by omega)
  obtain ⟨⟨value, form, _⟩, range⟩ := view.output j hj
  obtain ⟨size, bound⟩ := lockingFits limits
  have pool : (0x3000000 : Word).toNat = 0x3000000 := rfl
  have idx : j < (locking body).length := by simpa [locking] using hj
  have fits := (dataRange h (RV64.EngineWitness.Segment.listed (i := 15) rfl) (by omega)
    (by omega) idx).1
  rw [show (locking body)[j] = body.outputs.val[j].scriptPubKey.code.val by
    simp [locking]] at fits
  have room := (reserve_spec body.outputs.val[j].scriptPubKey.code.val.length).1
  have low : 0x3000000 ≤ (dataAt 0x3000000 (locking body) j).toNat := by
    have most : ((buffers (locking body)).take j).flatten.length ≤
        (buffers (locking body)).flatten.length := (List.take_sublist _ _).flatten.length_le
    rw [dataAt, Spend.TxFixture.scriptPtr, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  erw [view.outputStart]
  refine ⟨dataAt 0x3000000 (locking body) j, ?_⟩
  change Bip143.OutputRow ok z sp m (entry 0x2900000 40 j) _ _
  refine ⟨held _ _ (by omega) (by omega), value, ?_, range.bound,
    held _ _ (by omega) (by omega), ShaReply.reads rfl (by have := range.bound; omega)
      range.contents⟩
  unfold Storage at form
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at form
  exact form

end BtcLean.Impl.ISA.Core.Legacy
