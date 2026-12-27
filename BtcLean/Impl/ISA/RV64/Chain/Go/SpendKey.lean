import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.Chain.Go.InputAt
import BtcLean.Impl.ISA.RV64.Chain.Go.SetView

/-!
  # The keys of btcd's sets of spent outputs

  A set of wire.OutPoint compares the 36 bytes of its keys: the hash of the
  transaction and the index of the output.

  Checked claims:
  * `spendKey_injective`: different references have different keys.
  * `keyAt_spend`: the bytes of a hash and an index are such a key.
  * `InputAt.key`: an input in memory starts with its key.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {m : Memory}

/-- The bytes of a reference to an output in memory. -/
def spendKey (o : OutPoint) : List (BitVec 8) :=
  o.txid.bytes.map UInt8.toBitVec ++
    (List.range 4).map fun i => BitVec.ofNat 8 (o.vout.toNat >>> (8 * i))

/-- Different references have different bytes. -/
theorem spendKey_injective : Function.Injective spendKey := by
  intro a b eq
  have size (o : OutPoint) : (o.txid.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact o.txid.2
  obtain ⟨one, two⟩ := List.append_inj eq ((size a).trans (size b).symm)
  have hash : a.txid.bytes = b.txid.bytes :=
    List.map_injective_iff.mpr (fun _ _ => UInt8.toBitVec_inj.mp) one
  have number : a.vout.toNat = b.vout.toNat := by
    have la := a.vout.toNat_lt
    have lb := b.vout.toNat_lt
    have at_ (i : Nat) (_ : i < 4) :=
      congrArg (fun l : List (BitVec 8) => l[i]?.map BitVec.toNat) two
    have h0 := at_ 0 (by decide)
    have h1 := at_ 1 (by decide)
    have h2 := at_ 2 (by decide)
    have h3 := at_ 3 (by decide)
    simp [Nat.shiftRight_eq_div_pow] at h0 h1 h2 h3
    omega
  cases a
  cases b
  simp only [OutPoint.mk.injEq]
  exact ⟨Subtype.ext hash, UInt32.toNat_inj.mp number⟩

/-- A structure with the hash and the index has the bytes of the reference. -/
theorem keyAt_spend {a : Word} {o : OutPoint} (hash : Symbolic.Bytes m a o.txid.bytes)
    (index : readLE m (a + 32#64) 4 = BitVec.ofNat 64 o.vout.toNat) :
    keyAt m a 36 = spendKey o := by
  have size : (o.txid.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact o.txid.2
  refine List.ext_getElem (by simp [keyAt, spendKey, o.txid.2]) fun j one two => ?_
  have lt : j < 36 := by simpa [keyAt] using one
  simp only [keyAt, List.getElem_map, List.getElem_range]
  by_cases low : j < 32
  · simp only [spendKey]
    rw [List.getElem_append_left (by omega), List.getElem_map]
    exact hash j (by rw [List.length_map] at size; omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
    have four : k < 4 := by omega
    simp only [spendKey]
    rw [List.getElem_append_right (by omega)]
    simp only [size, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
    have := readLE_byte m (a + 32#64) (w := 4) (by decide) four
    rw [index] at this
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    refine this.symm.trans (BitVec.eq_of_toNat_eq ?_)
    have small := o.vout.toNat_lt
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]

/-- The key that btcd reads from an input. -/
theorem InputAt.key {a : Word} {i : SegwitInput} (h : InputAt G S a i)
    (still : Still S.I S.start m) : keyAt m a 36 = spendKey i.input.prevout := by
  refine .trans (List.map_congr_left fun j mem => ?_) (keyAt_spend (m := S.start) h.hash.value
    h.index)
  exact still _ (h.own _ (hits_offset (by have := List.mem_range.mp mem; omega)))

end BtcLean.Impl.ISA.RV64.Go
