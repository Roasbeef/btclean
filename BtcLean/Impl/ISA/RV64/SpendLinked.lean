import BtcLean.Impl.ISA.RV64.GoRuntimeLinked
import BtcLean.Impl.ISA.RV64.SpendAgree

/-!
  # The linked writers and hash functions in the concrete state on RV64

  The concrete memory holds the linked code of the wire writers, of bytes.Buffer, of
  TaggedHash and of HashB, and a table of tag hashes. So the code itself gives the
  facts that the signature hashes need.

  Checked claims:
  * The memory holds the code, the constants, the cells and the table that these
    functions read.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Runtime

set_option maxRecDepth 32768

variable {unlocking locking : List UInt8} {wit : Wit} {a : Word} {n : Nat}

private theorem linked_sub : ∀ t ∈ linkedTexts, t ∈ Digest.codeParts ++ code := by
  simp only [linkedTexts, BufferGrow.texts, Wire.writerTexts, Wire.texts, Wire.borrowTexts,
    Wire.deferTexts, Wire.tagTexts, TagHash.codes, List.cons_append, List.nil_append]
  pick_images

private theorem read_sub : ∀ t ∈ linkedConstants, t ∈ Digest.constantParts ++ data := by
  simp only [linkedConstants, GoType.base, GoType.image]
  pick_images

private theorem table_sub : ∀ t ∈ tagTables, t ∈ Digest.constantParts ++ data := by
  unfold tagTables
  pick_images

private theorem Low.both (low : Low a.toNat n) :
    Span (fun x => access.readable x ∧ Input x) a n :=
  low.input.mono fun _ input => ⟨trivial, input⟩

/-- The concrete memory holds the linked code of the writers and of the hash functions. -/
theorem linkage (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000) :
    Linkage access Input (mem unlocking locking wit) where
  texts t at_ := code_linked one two (linked_sub t at_)
  constants t at_ := data_held one two (read_sub t at_)
  quiet := ⟨Low.both (by decide), barrier_off one two⟩
  pool := Low.both (by decide)
  cell := Low.both (by decide)
  tags := by
    have held := (data_loaded (wit := wit) one two
      (t := (btcdRV64PrecomputedTags, Pinned.words [tagTable])) (by pick_image)).1
    have at_ : readLE (mem unlocking locking wit) btcdRV64PrecomputedTags 8 = tagTable := by
      simpa using Pinned.read_words held (i := 0) Nat.one_pos
    rw [at_]
    exact tag_map (fun t at_ => data_held one two (table_sub t at_))
      (data_held one two (by pick_image))
  zero := Low.both (by decide)

end BtcLean.Impl.ISA.RV64.Example
