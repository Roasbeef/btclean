import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # A vector of bytes in the memory of Core

  A `std::vector<unsigned char>` has three pointers to a block of the
  allocator: its start, the end of the contents and the end of the block. An
  empty vector may have no block. Its pointers are then null.

  Checked claims:
  * `ByteVector.taken`: the block is in use.
  * `ByteVector.moved`: the vector survives every step that leaves the object
    and the block alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a b : Word} {c k : Nat} {bytes : List UInt8}
  {m heap : Memory} {S : List (Word × Nat)}

/-- The vector object at `a` with its contents. The block at `b` has room for
`c` bytes. -/
structure ByteVector (p : Permissions) (H : Heap (Data p)) (a : Word) (bytes : List UInt8)
    (b : Word) (c : Nat) (m : Memory) : Prop where
  /-- The start of the block. -/
  first : readLE m a 8 = b
  /-- The end of the contents. -/
  last : readLE m (a + 8#64) 8 = b + BitVec.ofNat 64 bytes.length
  /-- The end of the block. -/
  edge : readLE m (a + 16#64) 8 = b + BitVec.ofNat 64 c
  /-- The contents fit the block. -/
  fit : bytes.length ≤ c
  /-- The block is not too large. -/
  small : c ≤ largeLimit
  /-- It does not wrap around the address space. -/
  wrap : b.toNat + c < 2 ^ 64
  /-- The program may use the block. -/
  own : Owned p.readable p.writable 1 (b, c)
  /-- There is a block, or the pointers are null. -/
  live : (c = 0 ∧ b = 0#64) ∨ 0 < c ∧ b ≠ 0#64 ∧ H.block m b c
  /-- The contents. -/
  same : Spells b bytes m

/-- The block is in use. -/
theorem ByteVector.taken (h : ByteVector p H a bytes b c m) : H.Owned m b c := by
  rcases h.live with ⟨rfl, _⟩ | ⟨_, _, live⟩
  · exact fun i lt => absurd lt (Nat.not_lt_zero i)
  · exact Heap.block_owned live

/-- A copied string of bytes. -/
theorem Spells.copied {d : Word} (h : Spells b bytes m) (same : Copy m heap d b bytes.length) :
    Spells d bytes heap := fun i lt => (same i lt).trans (h i lt)

/-- The vector survives steps elsewhere. -/
theorem ByteVector.moved (h : ByteVector p H a bytes b c m) (step : Since H [] S k m heap)
    (taken : H.Owned m a 24) (one : ∀ q ∈ S, Apart q (a, 24)) (two : ∀ q ∈ S, Apart q (b, c)) :
    ByteVector p H a bytes b c heap := by
  have object := step.copy taken one
  have block := step.copy h.taken two
  obtain ⟨first, last, edge, fit, small, wrap, own, live, same⟩ := h
  refine ⟨by rv_fact, by rv_fact, by rv_fact, fit, small, wrap, own, live.imp id ?_,
    same.copied (copy_head block fit)⟩
  rintro ⟨some, nonzero, live⟩
  exact ⟨some, nonzero, step.blocks _ _ some nonzero live (by simp)⟩

end BtcLean.Impl.ISA.RV64.Chain
