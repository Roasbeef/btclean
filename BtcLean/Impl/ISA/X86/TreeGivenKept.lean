import BtcLean.Impl.ISA.X86.TreePathGiven

/-!
  # The facts on a script path spend, later in the loop on x86-64

  Checked claims:
  * The facts depend only on the inputs and on four words of the engine.
  * The tapscript starts with at most 1000 items.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (split_items)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (stripAnnex)

variable {p : Permissions} {vm prog wit : Word} {i room most : Nat}
  {key control script : List UInt8} {inputs : List (List UInt8)} {items : List Item}
  {I J : Word → Prop} {m heap : Memory}

/-- The facts depend only on the inputs and on the words for the program. -/
theorem TreeGiven.kept
    (h : TreeGiven p vm i prog wit key control script inputs items room most I m)
    (same : ∀ x, I x → J x ∧ heap x = m x)
    (words : ∀ off, off = 384 ∨ off = 392 ∨ off = 400 ∨ off = 408 →
      readLE heap (vm + word off) 8 = readLE m (vm + word off) 8) :
    TreeGiven p vm i prog wit key control script inputs items room most J heap where
  input := h.input.steady same
  names := ⟨(words 392 (by decide)).trans h.names.1, (words 400 (by decide)).trans h.names.2.1,
    (words 384 (by decide)).trans h.names.2.2⟩
  large := (words 408 (by decide)).symm ▸ h.large
  size := h.size
  fixed := h.fixed.mono fun x mem => (same x mem).1
  flags := by
    have first := Taproot.read_kept (fun x mem => (same x mem).2) (h.fixed.field 0 4 (by decide))
    rw [show vm + word 0 = vm from BitVec.add_zero _] at first
    rw [first]
    exact h.flags
  marks :=
    ⟨(Taproot.read_kept (fun x mem => (same x mem).2) (h.fixed.field 80 2 (by decide))).trans
      h.marks.1,
    (Taproot.read_kept (fun x mem => (same x mem).2) (h.fixed.field 82 1 (by decide))).trans
      h.marks.2⟩
  split := h.split
  short := h.short

/-- The witness has at most 1000 items, so the script starts with fewer. -/
theorem TreeGiven.few
    (h : TreeGiven p vm i prog wit key control script inputs items room most I m) :
    inputs.length ≤ 1000 := by
  have all := h.input.few
  have parts := congrArg List.length h.split
  have less := (split_items h.split).2.1
  simp only [List.length_reverse, List.length_cons, List.length_map] at parts less
  omega

end BtcLean.Impl.ISA.X86.WitnessTree
