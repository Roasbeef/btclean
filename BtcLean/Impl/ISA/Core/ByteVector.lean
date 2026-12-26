import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.HeapWork

/-!
  # A byte vector and the block behind it

  Core keeps each element of the script stack in a `std::vector` of bytes.
  Its header has three pointers: the start of the block, the end of the
  contents and the end of the block. An empty vector may have no block.

  Checked claims:
  * The vector survives every change that misses its header and its block.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The vector with its header at `a` holds `bytes` in a block of `cap`
bytes at `ptr`. A capacity of zero means that there is no block. -/
structure ByteVector (m : Memory) (a ptr : Word) (cap : Nat) (bytes : List UInt8) : Prop where
  /-- The start of the block. -/
  first : readLE m a 8 = ptr
  /-- The end of the contents. -/
  last : readLE m (a + 8#64) 8 = ptr + word bytes.length
  /-- The end of the block. -/
  stop : readLE m (a + 16#64) 8 = ptr + word cap
  /-- The contents fit in the block. -/
  fits : bytes.length ≤ cap
  /-- The block is not larger than one request. -/
  small : cap ≤ 4000000
  /-- Only a vector without a block has a null pointer. -/
  null : cap = 0 ↔ ptr = 0
  /-- The contents. -/
  data : ShaReply.argument m ptr (word bytes.length) = bytes

variable {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {base m heap : Memory}
  {a ptr : Word} {cap k : Nat} {bytes : List UInt8} {rs mine : List (Word × Nat)}

/-- The blocks of a vector with a block. -/
theorem blocks_some (some : cap ≠ 0) : scriptBlocks ptr cap = [(ptr, cap)] :=
  ite_eq_right some

/-- The contents of a vector lie in its block. -/
theorem ByteVector.inside (h : ByteVector m a ptr cap bytes) (some : bytes ≠ []) :
    ∃ b ∈ scriptBlocks ptr cap, Part (ptr, bytes.length) b := by
  have := List.length_pos_iff.mpr some
  have := h.fits
  exact ⟨(ptr, cap), by rw [blocks_some (by omega)]; simp, .head h.fits⟩

/-- The length as a word. -/
theorem ByteVector.count (h : ByteVector m a ptr cap bytes) :
    (word bytes.length).toNat = bytes.length := by
  have := h.fits
  have := h.small
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The contents survive steps that miss the block. -/
theorem ByteVector.kept (h : ByteVector m a ptr cap bytes) (keep : H.Keeps rs m heap)
    (own : ∀ b ∈ scriptBlocks ptr cap, H.Owned m b.1 b.2)
    (gap : ∀ r ∈ rs, ∀ b ∈ scriptBlocks ptr cap, Apart r b) :
    ShaReply.argument heap ptr (word bytes.length) = bytes := by
  by_cases none : bytes = []
  · subst none
    simp [ShaReply.argument, word]
  obtain ⟨b, mem, part⟩ := h.inside none
  refine (keep.argument (h.count.symm ▸ fun i lt => ?_) (h.count.symm ▸ ?_)).trans h.data
  · exact (own b mem).hit (part _ (hits_offset lt))
  · exact Clear.apart (r := (ptr, bytes.length)) fun r mem' => (gap r mem' b mem).mono_right part

/-- The vector survives steps that miss its header and its block. -/
theorem ByteVector.keeps (h : ByteVector m a ptr cap bytes) (keep : H.Keeps rs m heap)
    (header : H.Owned m a 24) (own : ∀ b ∈ scriptBlocks ptr cap, H.Owned m b.1 b.2)
    (gap : ∀ r ∈ rs, Apart r (a, 24)) (gap2 : ∀ r ∈ rs, ∀ b ∈ scriptBlocks ptr cap, Apart r b) :
    ByteVector heap a ptr cap bytes := by
  have clear : Clear rs a 24 := Clear.apart (r := (a, 24)) gap
  have clear0 : Clear rs a 8 := by simpa using clear.field 0 8 (by decide)
  exact ⟨(keep.read (header.head 8 (by decide)) clear0).trans h.first,
    (keep.read (header.field 8 8 (by decide)) (clear.field 8 8 (by decide))).trans h.last,
    (keep.read (header.field 16 8 (by decide)) (clear.field 16 8 (by decide))).trans h.stop,
    h.fits, h.small, h.null, h.kept keep own gap2⟩

/-- A vector without contents and without a block. -/
theorem ByteVector.none (first : readLE m a 8 = 0) (last : readLE m (a + 8#64) 8 = 0)
    (stop : readLE m (a + 16#64) 8 = 0) : ByteVector m a 0 0 [] :=
  ⟨first, last, stop, le_rfl, by decide, by simp, by simp [ShaReply.argument, word]⟩

end BtcLean.Impl.ISA.Core
