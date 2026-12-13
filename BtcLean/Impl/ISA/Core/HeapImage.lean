import BtcLean.Impl.ISA.Core.Heap
import BtcLean.Impl.ISA.Core.Space

/-!
  # Live symbols and caller slots across allocation

  The reader and both allocation symbols must be mapped in the actual
  memory at each transfer. The x86-64 CALL stores its return address
  below the two spills. RV64 uses a link register.

  Checked claims:
  * A live symbol disjoint from the call slots remains mapped.
  * The x86-64 return store preserves both caller words, and all
    three writes together preserve every read outside the 24 bytes.
  * Preserving the live caller words suffices to reload both spills.
-/

namespace BtcLean.Impl.ISA.Core.Heap

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (Keeps)

/-- The symbol is live, mapped and outside the call's scratch slots. -/
structure Image (live : Word → Prop) (bottom : Word) (size : Nat) (m : Memory)
    (base : Word) (code : Array (BitVec 8)) : Prop where
  /-- The runtime must preserve every byte of this symbol. -/
  span : Span live base code.size
  /-- Saving the caller operands leaves the symbol intact. -/
  apart : DisjointRead bottom size base code.size
  /-- The loaded bytes agree with the pinned image. -/
  mapped : Text.Mapped base code m

variable {live : Word → Prop} {base bottom sp lo hi pc : Word} {size : Nat} {m out : Memory}
  {code : Array (BitVec 8)}

/-- The entire image remains available after any change respecting the frame. -/
theorem Image.after (image : Image live bottom size m base code)
    (keep : Preserved live bottom size m out) : Image live bottom size out base code :=
  ⟨image.span, image.apart, keep.mapped image.span image.apart image.mapped⟩

/-- An x86-64 call also pushes the return word below the spills. -/
def push (m : Memory) (sp lo hi pc : Word) : Memory :=
  store64 (save m sp lo hi) (sp - 8) pc

/-- The two spill slots lie inside the 24 bytes reserved for an x86-64 call. -/
theorem spills {a : Word} {j : Nat} (room : DisjointRead (sp - 8) 24 a j) :
    DisjointRead sp 16 a j := by
  have h := room.storeField 8 16 (by decide)
  rw [show sp - 8 + BitVec.ofNat 64 8 = sp from BitVec.sub_add_cancel _ _] at h
  exact h

/-- The return word is the first of the three x86-64 stack slots. -/
theorem push_frame (m : Memory) (sp lo hi pc : Word) :
    Framed m (push m sp lo hi pc) (sp - 8) 24 := by
  intro a j safe
  exact ((Output.narrow safe (by decide : 8 ≤ 24)).read_store _ _).trans
    (save_frame m sp lo hi a j (spills safe))

/-- The x86-64 return word and both caller spills are available at helper entry. -/
theorem push_words (m : Memory) (sp lo hi pc : Word) :
    readLE (push m sp lo hi pc) (sp - 8) 8 = pc ∧
    readLE (push m sp lo hi pc) sp 8 = lo ∧ readLE (push m sp lo hi pc) (sp + 8) 8 = hi := by
  have sep : Apart (sp - 8) sp 16 := by
    have h := DisjointRead.atOffsets (sp - 8) (dst := 0) (src := 8)
      (width := 8) (count := 16) (by decide)
    rw [BitVec.sub_add_cancel] at h
    simpa using h
  have first : Apart (sp - 8) sp 8 := fun i h => sep i (by omega)
  exact ⟨readLE_store64 .., (first.read_store _ _).trans (save_words ..).1,
    ((sep.field 8 8 (by decide)).read_store _ _).trans (save_words ..).2⟩

/-- Preserving the live stack slots retains both spilled operands. -/
theorem reload (stack : Span live sp 16) (keep : Keeps live m out)
    (words : readLE m sp 8 = lo ∧ readLE m (sp + 8) 8 = hi) :
    readLE out sp 8 = lo ∧ readLE out (sp + 8) 8 = hi := by
  have first : Span live sp 8 := by simpa using stack.field 0 8 (by decide)
  exact ⟨(keep.read first).trans words.1,
    (keep.read (stack.field 8 8 (by decide))).trans words.2⟩

end BtcLean.Impl.ISA.Core.Heap
