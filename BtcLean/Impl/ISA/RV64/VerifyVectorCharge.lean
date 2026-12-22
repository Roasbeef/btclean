import BtcLean.Impl.ISA.RV64.VerifyKeyHashCharge
import BtcLean.Impl.ISA.RV64.VerifyVectorActive

/-!
  # Charging an opcode above nullable items

  Checked claims:
  * The checked count update keeps all slots and preserves the caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open Core.SequencePool (reader)
variable {hash : List UInt8} {array : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (Items)
variable {items : Items} {position count : Nat} {cursor : Word}
variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A charge writes only the operation count. In particular it
leaves every occupied header and payload at its prior address. -/
theorem VectorActive.chargedStore
    (state : VectorActive hash items array position count cursor s ctx) :
    Eval.Payload.Initial.Slots permissions ctx.reserved (Eval.charged s.mem (child sp) count)
      (sp + 56)
      items array 4 (reader 20) 20 := by
  have store := state.store
  refine ⟨store.pos, store.fits, store.header.after ?_, store.afterReads ?_, store.reader⟩
  · have clear : DisjointRead (child sp + 72) 8 (sp + 56) 24 := away (by decide)
    exact fun i hi => (clear.field i 8 hi).read_store _ _
  exact fun _ _ _ gap => (gap _ _ (ctx.span (by decide))).read_store _ _

/-- The linked operation-count store leaves the reader capacity
and cursor intact. The dispatcher preserves all live registers. -/
theorem VectorActive.charged (state : VectorActive hash items array position count cursor s ctx)
    (path : CheckedTrace permissions s t) (mem : t.mem = Eval.charged s.mem (child sp) count)
    (keep : ∀ j, j ∉ [8, 11, 12, 13, 14, 15] → t.regs j = s.regs j) :
    VectorActive hash items array position (count + 1) cursor t ctx := by
  obtain ⟨r, dst, obj, caller, ⟨top, gp, tp, stk, script, err⟩, ver, idx, active, last⟩ :=
    state.caller
  have saved := ctx.charge caller count
  obtain ⟨finish, vec⟩ := state.vector
  refine ⟨state.image.trace path, mem.symm ▸ state.control.charge,
    (keep 21 (by decide)).trans state.baseVersion, ⟨r, dst, obj, mem.symm ▸ saved,
      ⟨(keep 2 (by decide)).trans top, (keep 3 (by decide)).trans gp,
      (keep 4 (by decide)).trans tp, (keep 9 (by decide)).trans stk,
      (keep 18 (by decide)).trans script, (keep 19 (by decide)).trans err⟩,
      (keep 22 (by decide)).trans ver, (keep 23 (by decide)).trans idx,
      (keep 24 (by decide)).trans active, (keep 27 (by decide)).trans last⟩,
    ?_, ⟨finish, ?_⟩, mem.symm ▸ state.chargedStore⟩
  · rw [mem, Eval.charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact state.current
  have clear : DisjointRead (child sp + 72) 8 (child sp + 312) 24 := away (by decide)
  rw [mem]
  exact vec.after fun i hi => (clear.field i 8 hi).read_store _ _

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
