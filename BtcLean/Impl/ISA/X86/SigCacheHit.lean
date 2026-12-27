import BtcLean.Impl.ISA.X86.SigCacheExists

/-!
  # A found entry of btcd's signature cache on x86-64

  After the lookup Exists has the six words of the entry in its frame. The
  signature and the key are heap objects that no code changes, so the words
  still name the same bytes after the release of the lock.

  Checked claims:
  * Bytes that a routine may rely on and that lie outside its frame and its
    arguments are a source for the frame.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Tokenizer (word)

namespace Exists

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start : Memory}

/-- A slice whose bytes a routine at `sp` may rely on is a source for its
frame. -/
theorem Fixed.source {g sp ptr : Word} {D n : Nat} {m : Memory}
    (f : GoFrame p H ⟨sp, D, layout.top⟩ g I start m)
    (span : Span (Fixed p H seen sp m) ptr n) : Source p H ⟨sp, D, layout.top⟩ m ptr n := by
  refine ⟨span.mono fun _ h => h.1, span.mono fun _ h => h.2.1, span.mono fun a h => ?_⟩
  have deep := f.held.deep
  have top := (f.held.base f.held.write).1
  have high := h.2.1.high
  have far := h.2.2
  have bound := a.isLt
  dsimp only at deep top
  change D + layout.top ≤ (a - (sp - word D)).toNat
  rw [BitVec.toNat_sub, StackArea.below_nat (by omega)]
  rw [BitVec.toNat_sub] at far
  change layout.top ≤ _ at far
  omega

/-- The words of a found entry. The bytes that they name are sources for the
frame, and the check of the entry passes. -/
structure Hit (p : Permissions) (H : GoHeap) (sp : Word) (D : Nat) (m : Memory) (hash : List UInt8)
    (x : Nat → Word) (sig key : List UInt8) : Prop where
  /-- The length of the signature. -/
  sigSize : x 1 = word sig.length
  /-- The length of the key. -/
  keySize : x 4 = word key.length
  /-- The memory of the signature. -/
  sigSource : Source p H ⟨sp, D, layout.top⟩ m (x 0) sig.length
  /-- The memory of the key. -/
  keySource : Source p H ⟨sp, D, layout.top⟩ m (x 3) key.length
  /-- The bytes of the signature. -/
  sigBytes : Stored (x 0) sig m
  /-- The bytes of the key. -/
  keyBytes : Stored (x 3) key m
  /-- The check passes. -/
  valid : Valid hash sig key
  /-- Both lengths fit 31 bits. -/
  small : sig.length < 2 ^ 31 ∧ key.length < 2 ^ 31

end Exists

end BtcLean.Impl.ISA.X86.SigCache
