import SailTrace
import BtcLean.Impl.ISA.RuntimeData

/-!
  # Carrying certified RV64 images across service responses

  A service changes memory outside its protected region. The already
  checked halfwords and permissions remain available when all of the
  code bytes lie in that region.

  Checked claims:
  * Preserving the image spans preserves the loaded family and its
    Sail decoding certificates.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV

/-- A service reply preserving each executable image retains the
permission, mapping and decoding certificate for every image. -/
theorem Loaded.keep {p : Permissions} {images : Word → Array (BitVec 8) → Prop}
    {protect : Word → Prop} {m heap : Memory}
    (loaded : Loaded p images m)
    (spans : ∀ a code, images a code → Span protect a code.size)
    (frame : Tokenizer.Keeps protect m heap) :
    Loaded p images heap := by
  intro a code member
  obtain ⟨ex, mapped, cert⟩ := loaded a code member
  exact ⟨ex, frame.mapped (spans a code member) mapped, cert⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.Loaded.keep

end BtcLean.Impl.ISA.RV64.SailCheck
