import BtcLean.Impl.ISA.RV64.GoRuntimeBuffer
import BtcLean.Impl.ISA.RV64.GoRuntimeSchnorr
import BtcLean.Impl.ISA.RV64.GoRuntimeTree
import BtcLean.Impl.ISA.RV64.LeafCode
import BtcLean.Impl.ISA.RV64.LoopServices
import BtcLean.Impl.ISA.RV64.SeparatorSite
import BtcLean.Impl.ISA.RV64.SpendTaproot
import BtcLean.Impl.ISA.RV64.TreePathCarry

/-!
  # The code of a Taproot script path in the concrete state on RV64

  Checked claims:
  * The concrete memory holds the code of the commitment check and of the check
    of a tapscript.
  * The library of simple functions meets the contracts of both.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.Taproot (TreeTools treeTexts treeConstants)
open BtcLean.Impl.ISA.RV64.WitnessTree (LeafCode constantCarry)

set_option maxRecDepth 32768

variable {unlocking locking : List UInt8} {wit : Wit}

private theorem text_sub : ∀ t ∈ treeTexts, t ∈ Digest.codeParts ++ code := by
  simp only [treeTexts]
  pick_images

private theorem constant_sub : ∀ t ∈ treeConstants, t ∈ Digest.constantParts ++ data := by
  simp only [treeConstants]
  pick_images

private theorem tag_sub (k : Taproot.TapTag) : k.rv64.1 ∈ Digest.constantParts ++ data ∧
    k.rv64.2 ∈ Digest.constantParts ++ data := by
  cases k <;> simp only [Taproot.TapTag.rv64] <;> constructor <;> pick_image

/-- The record of an opcode is an input. -/
private theorem row_input (op : UInt8) :
    Span Input (Tokenizer.record btcdRV64OpcodesBase op) 32 := by
  have lt := op.toNat_lt
  have at_ : (Tokenizer.record btcdRV64OpcodesBase op).toNat = 0xa74aa0 + op.toNat * 32 := by
    simp only [Tokenizer.record, btcdRV64OpcodesBase, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.reduceToNat]
    omega
  refine Low.input ?_
  unfold Low
  omega

private theorem fits : arena.strict.charge 600 ≤ 600 ∧ arena.strict.charge 32 ≤ 600 := by
  decide

section

variable (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)

include one two

/-- The runtime and the code of the commitment check. -/
theorem tree_tools : TreeTools access (Responds respond) arena.strict Input
    (mem unlocking locking wit) 0x1000 600 600 where
  base := { taproot_hash one two with deep := le_rfl }
  texts t at_ := code_linked one two (text_sub t at_)
  constants t at_ := data_held one two (constant_sub t at_)
  tags k := ⟨data_held one two (tag_sub k).1, data_held one two (tag_sub k).2⟩
  calls := responds ▸ commits usable (by decide) fits.2
  bytes := responds ▸ annexes usable (by decide) fits.1 fits.2
  moves := responds ▸ Runtime.moves usable
  keys := responds ▸ schnorr
  errors := responds ▸ raises usable

/-- The code and the tables for the opcodes of a tapscript. -/
theorem leaf_code : LeafCode access (Responds respond) arena.strict thread Input
    (mem unlocking locking wit) 600 where
  code J m vm main sub same := by
    have text {t : Word × Array (BitVec 8)} (at_ : t ∈ Digest.codeParts ++ code) :
        Linked access J m t := (code_linked one two at_).move sub same
    have type {t : Word × Array (BitVec 8)} (at_ : t ∈ Digest.constantParts ++ data) :
        Constant access J m t := constantCarry (data_held one two at_) sub same
    have low {a : Word} {n : Nat} (h : Low a.toNat n) : Span J a n := h.input.mono sub
    have slot : Span Input btcdRV64Slot 8 := Low.input (by decide)
    have records : Span Input btcdRV64OpcodesBase (256 * 32) := Low.input (by decide)
    have live := Separators.tables_kept (K := Input) same slot records (Low.input (by decide))
      (tables_live (wit := wit) one two)
    have off : readLE m btcdRV64Barrier 4 = 0 :=
      (Taproot.read_kept same (Low.input (by decide))).trans (barrier_off one two)
    have row (op : UInt8) : Span Input (Tokenizer.record btcdRV64OpcodesBase op) 32 := row_input op
    have boxes : Boxes access (Responds respond) arena.strict := responds ▸ Runtime.boxes usable
    exact {
      parse := {
        parser := text (by pick_image)
        next := text (by pick_image)
        jump := text (by pick_image)
        table := ⟨by decide, fun _ => ⟨(row _).1, fun _ _ => trivial⟩, fun op => (row op).mono sub,
          fun op => (live.2 op).1, fun op => (live.2 op).2.1⟩
        barrier := ⟨low (by decide), ⟨by decide, readable (by decide)⟩, off⟩
        errors := {
          box := ⟨text (by pick_image), text (by pick_image), type (by pick_image), boxes⟩
          twoJump := text (by pick_image)
          twoCode := text (by pick_image)
          two := responds ▸ Runtime.concats usable
          fourJump := text (by pick_image)
          fourCode := text (by pick_image)
          four := responds ▸ Runtime.quads usable
          names := fun op => by
            have old := Tokenizer.names_rv64 (records_mapped (wit := wit) one two) op
            have one := Taproot.read_kept same ((row op).field 8 8 (by decide))
            have two := Taproot.read_kept same ((row op).field 16 8 (by decide))
            dsimp only at old ⊢
            rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, show (16 : Word) = BitVec.ofNat 64 16
              from rfl, one, two]
            exact old
          data := ⟨by decide, fun _ _ _ => trivial⟩ } }
      slot := ⟨low (by decide), by decide, readable (by decide)⟩
      records := records.mono sub
      hits := low (by decide)
      live := live
      refill := {
        set := text (by pick_image)
        drop := text (by pick_image)
        nip := text (by pick_image)
        errors := ⟨text (by pick_image), text (by pick_image), boxes, type (by pick_image)⟩
        barrier := ⟨⟨by decide, readable (by decide)⟩, low (by decide), off⟩ }
      growJump := text (by pick_image)
      growCode := text (by pick_image)
      grow := responds ▸ Runtime.grows usable
      type := type (by pick_image) }
  scan := code_linked one two (by pick_image)
  flags := readable (by decide)
  pay n hn := by
    change 8 * ((n + 7) / 8) + 8 * ((24 + 7) / 8) ≤ 600
    omega

end

end BtcLean.Impl.ISA.RV64.Example
