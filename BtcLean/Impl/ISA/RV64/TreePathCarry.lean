import BtcLean.Impl.ISA.RV64.TreePathOpened

/-!
  # The premises of a Taproot script path in a later memory on RV64

  Checked claims:
  * The code, the constants and the services for the commitment serve a later
    memory with the same inputs, also with more inputs.
  * The control block and the script are the last two items that the rule of
    Script leaves after it removes the annex.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Taproot (TreeTools)
open BtcLean.Script.Taproot (stripAnnex)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {m heap : Memory}
  {e fee most : Nat} {t : Word × Array (BitVec 8)} {witness inputs : List (List UInt8)}
  {control script : List UInt8}

/-- A constant stays in place. -/
theorem constantCarry (h : Constant p I m t) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) : Constant p J heap t :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- The parts for the commitment serve a later memory. -/
theorem treeCarry (h : TreeTools p lib H I m e fee most) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) : TreeTools p lib H J heap e fee most :=
  { h with
    base :=
      { h.base with
        texts := fun t mem => (h.base.texts t mem).move sub same
        constants := fun t mem => constantCarry (h.base.constants t mem) sub same
        types := fun k => constantCarry (h.base.types k) sub same
        wire := h.base.wire.widen sub same }
    texts := fun t mem => (h.texts t mem).move sub same
    constants := fun t mem => constantCarry (h.constants t mem) sub same
    tags := fun k => ⟨constantCarry (h.tags k).1 sub same, constantCarry (h.tags k).2 sub same⟩ }

/-- The places of the control block and of the script in the witness. -/
theorem split_items (split : (stripAnnex witness).reverse = control :: script :: inputs) :
    2 ≤ (stripAnnex witness).length ∧ (stripAnnex witness).length ≤ witness.length ∧
      witness[(stripAnnex witness).length - 1]? = some control ∧
      witness[(stripAnnex witness).length - 2]? = some script := by
  have parts : stripAnnex witness = inputs.reverse ++ [script, control] := by
    have h := congrArg List.reverse split
    simpa using h
  have before : ∃ rest, witness = stripAnnex witness ++ rest := by
    unfold stripAnnex
    split
    · rcases List.eq_nil_or_concat witness with rfl | ⟨init, last, rfl⟩
      · exact ⟨[], rfl⟩
      · exact ⟨[last], by simp⟩
    · exact ⟨[], by simp⟩
  obtain ⟨rest, whole⟩ := before
  generalize stripAnnex witness = kept at parts whole
  subst whole parts
  exact ⟨by simp, by simp, by simp, by simp⟩

end BtcLean.Impl.ISA.RV64.WitnessTree
