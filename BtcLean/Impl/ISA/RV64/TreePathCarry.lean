import BtcLean.Impl.ISA.RV64.TreePathOpened

/-!
  # The premises of a Taproot script path in a later memory on RV64

  Checked claims:
  * The code, the constants and the services for the commitment serve a later
    memory with the same inputs, also with more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Taproot (TreeTools)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {m heap : Memory}
  {e fee most : Nat} {t : Word × Array (BitVec 8)}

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
        buffer := h.base.buffer.widen sub same
        wire := h.base.wire.widen sub same
        writers := h.base.writers.widen sub same
        tagged := h.base.tagged.widen sub same }
    texts := fun t mem => (h.texts t mem).move sub same
    constants := fun t mem => constantCarry (h.constants t mem) sub same
    tags := fun k => ⟨constantCarry (h.tags k).1 sub same, constantCarry (h.tags k).2 sub same⟩ }

end BtcLean.Impl.ISA.RV64.WitnessTree
