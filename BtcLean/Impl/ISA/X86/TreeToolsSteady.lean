import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.TreeTools

/-!
  # The parts of the script commitment at a later memory on x86-64

  Checked claim: the code and the constants for the commitment check depend only
  on the inputs of the routine. They serve every later memory with the same
  inputs.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth e fee most : Nat}
  {I J : Word → Prop} {m heap : Memory}

/-- The parts that the signature hash uses as well. -/
theorem Tools.steady (h : Tools p lib H depth I m e fee most)
    (same : ∀ x, I x → J x ∧ heap x = m x) : Tools p lib H depth J heap e fee most :=
  { h with
    texts := fun t mem => (h.texts t mem).steady same
    constants := fun t mem => (h.constants t mem).steady same
    types := fun k => (h.types k).steady same
    buffer := h.buffer.widen (fun x mem => (same x mem).1) fun x mem => (same x mem).2
    wire := h.wire.widen (fun x mem => (same x mem).1) fun x mem => (same x mem).2
    writers := h.writers.widen (fun x mem => (same x mem).1) fun x mem => (same x mem).2
    tagged := h.tagged.widen (fun x mem => (same x mem).1) fun x mem => (same x mem).2 }

/-- The parts of the commitment check. -/
theorem TreeTools.steady (h : TreeTools p lib H I m e fee most)
    (same : ∀ x, I x → J x ∧ heap x = m x) : TreeTools p lib H J heap e fee most :=
  { h with
    base := h.base.steady same
    texts := fun t mem => (h.texts t mem).steady same
    constants := fun t mem => (h.constants t mem).steady same
    tags := fun k => ⟨(h.tags k).1.steady same, (h.tags k).2.steady same⟩ }

end BtcLean.Impl.ISA.X86.Taproot
