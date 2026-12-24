import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.Slices

/-!
  # Reading a script object across storage calls

  A routine reads its input long after it has started. Its own stores and
  the storage functions have changed memory since then, but not the
  object or its contents.

  Checked claims:
  * The object survives every step that keeps its bytes.
  * A part of a stored script is the matching part of its bytes.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {H : Heap ok} {m heap : Memory} {obj data a : Word} {cap n q : Nat}
  {bytes : List UInt8} {rs : List (Word × Nat)}

/-- The object survives if its own bytes and its contents do. -/
theorem HeapScript.keeps (h : HeapScript m obj data cap bytes) (keep : H.Keeps rs m heap)
    (own : H.Owned m obj 32) (ownData : H.Owned m data bytes.length) (gap : Clear rs obj 32)
    (gapData : Clear rs data bytes.length) : HeapScript heap obj data cap bytes := by
  have value : (word bytes.length).toNat = bytes.length := by
    have := h.short
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have at_ (o n : Nat) (fit : o + n ≤ 32) :
      readLE heap (obj + BitVec.ofNat 64 o) n = readLE m (obj + BitVec.ofNat 64 o) n :=
    keep.read (own.field o n fit) (gap.field o n fit)
  refine ⟨h.form.imp (fun f => ⟨f.1, f.2.1, f.2.2.1, (at_ 28 4 (by decide)).trans f.2.2.2⟩)
    fun f => ⟨f.1, (at_ 28 4 (by decide)).trans f.2.size, ?_, (at_ 8 4 (by decide)).trans
      f.2.room, f.2.fits, f.2.small⟩,
    (keep.argument (value.symm ▸ ownData) (value.symm ▸ gapData)).trans h.bytes⟩
  exact (keep.read (own.head 8 (by decide)) fun r mem i lt => gap r mem i (by omega)).trans f.2.ptr

/-- A part of a slice. -/
theorem slice_part (h : ShaReply.argument m a (word bytes.length) = bytes)
    (fit : q + n ≤ bytes.length) (small : bytes.length < 2 ^ 64) :
    ShaReply.argument m (a + word q) (word n) = (bytes.drop q).take n := by
  apply List.ext_getElem
  · rw [slice_length m _ (by omega), List.length_take, List.length_drop]
    omega
  · intro i left right
    rw [slice_length m _ (by omega)] at left
    have one := slice_byte h (i := q + i) (by omega)
    have count : (word n).toNat = n := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [ShaReply.argument, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact congrArg UInt8.ofBitVec one

end BtcLean.Impl.ISA
