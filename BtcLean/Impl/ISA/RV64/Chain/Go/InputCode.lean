import BtcLean.Impl.ISA.RV64.WideLoaded
import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # Code among the inputs of a run

  No Go function changes the code. If the addresses of an image are inputs, then the image is
  loaded in every state that has the same inputs.

  Checked claims:
  * `Linked.still`: a family of images is loaded in each memory with the same inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- The addresses of a family of images are inputs. -/
def CodeInput {κ : Type} (I : Word → Prop) (images : κ → CodeImage) : Prop :=
  ∀ k, Within I ((images k).base, (images k).bytes.size)

/-- The images are loaded in each memory with the same inputs. -/
theorem Linked.still {κ : Type} {p : Permissions} {images : κ → CodeImage} {I : Word → Prop}
    {start m : Memory} (h : Linked p images start) (own : CodeInput I images)
    (still : Still I start m) : Linked p images m := fun k => by
  obtain ⟨mapped, access⟩ := h k
  refine ⟨fun i lt => (still _ (own k _ ?_)).trans (mapped i lt), access⟩
  have := access.2.1
  change ((images k).base + BitVec.ofNat 64 i - (images k).base).toNat < _
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact lt

end BtcLean.Impl.ISA.RV64.Wide
