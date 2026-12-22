import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualImage
import BtcLean.Impl.ISA.RV64.VerifyVectorActive

/-!
  # Retaining the loaded image and stack

  Checked claims:
  * A transition that leaves memory and the loop registers intact preserves the vector state.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {r : Nat → Word}
variable {hash : List UInt8} {array : Word} {t : State}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (Items)
variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Any read-only path that keeps the loop registers preserves
the complete active interpreter state. -/
theorem VectorActive.preserved {items : Items} {position count : Nat} {cursor : Word}
    (h : VectorActive hash items array position count cursor s ctx)
    (mem : t.mem = s.mem) (keep : LoopRegs s.regs t.regs) :
    VectorActive hash items array position count cursor t ctx := by
  obtain ⟨r, dst, obj, caller, ⟨top, gp, tp, stk, script, err⟩, ver, idx, active, last⟩ :=
    h.caller
  refine ⟨mem.symm ▸ h.image, mem.symm ▸ h.control,
    (keep 21 (by decide)).trans h.baseVersion, ⟨r, dst, obj, mem.symm ▸ caller,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩, mem.symm ▸ h.current, mem.symm ▸ h.vector, mem.symm ▸ h.store⟩
  · exact (keep 2 (by decide)).trans top
  · exact (keep 3 (by decide)).trans gp
  · exact (keep 4 (by decide)).trans tp
  · exact (keep 9 (by decide)).trans stk
  · exact (keep 18 (by decide)).trans script
  · exact (keep 19 (by decide)).trans err
  · exact (keep 22 (by decide)).trans ver
  · exact (keep 23 (by decide)).trans idx
  · exact (keep 24 (by decide)).trans active
  exact (keep 27 (by decide)).trans last

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
