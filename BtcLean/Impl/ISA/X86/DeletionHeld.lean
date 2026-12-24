import BtcLean.Impl.ISA.X86.DeletionEntry
import BtcLean.Impl.ISA.X86.GoCopies

/-!
  # The output buffer of FindAndDelete on x86-64

  The buffer is as large as the script. It was free when the routine was
  called, and only the byte moves write to it.

  Checked claims:
  * A block that writes only to the frame keeps the buffer and its bytes.
-/

namespace BtcLean.Impl.ISA.X86.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The frame holds the words `l`, and the buffer of `size` bytes starts with
`out`. -/
structure Held (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (buf : Word) (size : Nat) (out : List UInt8) (l : Fields)
    (m : Memory) : Prop where
  /-- The frame. -/
  kept : Kept p H layout sp g depth I start first l (H.charge size) m
  /-- The routine owns the buffer. -/
  own : GoOwned p H ⟨sp, depth, layout.top⟩ I buf size m
  /-- The buffer was free at the entry. -/
  free : ∀ i, i < size → ¬H.live first (buf + word i)
  /-- The output so far. -/
  stored : Stored buf out m
  /-- The output fits in the buffer. -/
  room : out.length ≤ size

variable {p : Permissions} {H : GoHeap} {sp g buf : Word} {depth size : Nat} {I : Word → Prop}
  {start first m heap : Memory} {out : List UInt8} {l l' : Fields}

/-- A block that writes only to the frame keeps the buffer. -/
theorem Held.join (h : Held p H sp g depth I start first buf size out l m)
    (k : Kept p H layout sp g depth I start m l' 0 heap) :
    Held p H sp g depth I start first buf size out l' heap where
  kept := h.kept.join k
  own := h.own.after k.effect.grown
  free := h.free
  stored i hi := (k.same (.owned h.own) i (hi.trans_le h.room)).trans (h.stored i hi)
  room := h.room

end BtcLean.Impl.ISA.X86.Deletion
