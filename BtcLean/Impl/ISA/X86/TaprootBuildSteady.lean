import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.TaprootSpendRun

/-!
  # The parts of the signature check at a later memory on x86-64

  Checked claim: the code, the constants and the services for the check of a key
  spend depend only on the inputs. They serve every later memory with the same
  inputs.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The code and the services for the check of a key spend depend only on the inputs. -/
theorem BuildTools.steady {p : Permissions} {lib : Library} {H : GoHeap}
    {depth e fee most : Nat} {I J : Word → Prop} {m heap : Memory}
    (h : BuildTools p lib H depth I m e fee most) (same : ∀ x, I x → J x ∧ heap x = m x) :
    BuildTools p lib H depth J heap e fee most where
  verify := { h.verify with
    hash := { h.verify.hash with
      texts := fun t mem => (h.verify.hash.texts t mem).steady same
      constants := fun t mem => (h.verify.hash.constants t mem).steady same
      types := fun k => (h.verify.hash.types k).steady same
      buffer := h.verify.hash.buffer.widen (fun x mem => (same x mem).1) fun x mem =>
        (same x mem).2
      wire := h.verify.hash.wire.widen (fun x mem => (same x mem).1) fun x mem => (same x mem).2
      writers := h.verify.hash.writers.widen (fun x mem => (same x mem).1) fun x mem =>
        (same x mem).2
      tagged := h.verify.hash.tagged.widen (fun x mem => (same x mem).1) fun x mem =>
        (same x mem).2 }
    texts := fun t mem => (h.verify.texts t mem).steady same
    table := h.verify.table.steady same
    annex := h.verify.annex.widen (fun x mem => (same x mem).1) fun x mem => (same x mem).2
    quiet := ⟨span_steady h.verify.quiet.1 same,
      (read_steady h.verify.quiet.1 same).trans h.verify.quiet.2⟩ }
  parse := { h.parse with
    texts := fun t mem => (h.parse.texts t mem).steady same
    type := h.parse.type.steady same }
  text := h.text.steady same

end BtcLean.Impl.ISA.X86.Taproot
