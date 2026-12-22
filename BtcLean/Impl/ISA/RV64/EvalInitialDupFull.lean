import BtcLean.Impl.ISA.RV64.EvalDupFull
import BtcLean.Impl.ISA.RV64.EvalInitialDupTop
import BtcLean.Impl.ISA.RV64.EvalInitialDupInvoke

/-!
  # The RV64 growth call for a nonempty key above a null item

  Checked claims:
  * The helper arguments contain the exact top payload.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array buf ptr : Word} {r : Nat → Word} {m : Memory}
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
variable {live : Word → Prop} {response : State → Option State} {bias fn limit : Word}
  {s t : State} {bytes : List UInt8}
open Payload.Sequence (Context Incoming protect protectSpan)
variable {data stop guard canary : Word}
variable {items : StackItems.Items} {count : Nat}
variable {i : Nat} {tail : List UInt8}

/-- A full inherited stack gives the growth helper the original
ordered slots and a separate temporary. Its saved cursor still
points to the first unread byte of the locking program. -/
theorem Prefix.vectorCall
    (prefixRun : Prefix p m r (bias + coreRV64EvalScriptBase) sp guard canary data stop s)
    (ctx : Context p live m r bias fn sp guard canary data stop (0x76 :: tail))
    (entries : Incoming p live s.mem r items array (i + 1))
    (size : items.length = i + 1) (limit : items.length ≤ 1000)
    (last : items[i]? = some (buf, bytes))
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (path : CheckedTrace p ⟨bias + coreRV64EvalScriptBase, r, m⟩ s)
    (lib : Payload.AppendLibrary p live bias fn sp r m bytes.length)
    (runtime : Allocate p (protect live items array (i + 1)) response
      (bias + coreRV64EvalScriptBase) sp bytes.length s)
    (move : 1 < bytes.length → Memmove.Runtime p (protect live items array (i + 1)) fn response) :
    let base := bias + coreRV64EvalScriptBase
    ∃ ptr t, ToGrowth p (protect live items array items.length) response base fn sp buf
        ptr bytes.length s t ∧
      VectorCall p live base sp guard canary stop array buf ptr bytes r m t items (data + 1) ∧
      LoopRegs s.regs t.regs ∧ readLE t.mem (sp + 72) 8 = 1 ∧
      ScriptRange t.mem (data + 1) stop tail ∧
      Heap.Preserved (protect live items array items.length) (sp + 648) 24 s.mem t.mem := by
  obtain ⟨ptr, t, run, here, link, stack, endPtr, src, held, stopEq, cursor, count,
      suffix, inherited, fresh, full, kept, exit, prior⟩ :=
    prefixRun.growVectors ctx entries size last pos bound path lib runtime move
  rw [← size] at run endPtr inherited fresh kept
  have preserved : Heap.Preserved live (sp + 648) 24 s.mem t.mem :=
    fun _ _ span => kept _ _ (protectSpan span)
  have field := slotRead preserved ctx.env.caller
  obtain ⟨handler, _, _, balanced, _⟩ := prefixRun
  obtain ⟨top, gp, tp, dst, scr, err⟩ := handler.2.1
  refine ⟨ptr, t, run, ⟨here, link, stack, endPtr, src,
    ⟨(held _ (by decide)).trans top, (held _ (by decide)).trans gp,
      (held _ (by decide)).trans tp, (held _ (by decide)).trans dst,
      (held _ (by decide)).trans scr, (held _ (by decide)).trans err⟩,
    stopEq, cursor, (field _ (by decide) (by decide)).trans balanced, exit,
    inherited, by rw [List.getLast?_eq_getElem?, size]; exact last,
    limit, fresh, full, prior, ?_⟩, held, count, suffix, kept⟩
  intro _ _ image exec span
  exact run.mapped (path.mapped image exec.2) exec (protectSpan span)

end BtcLean.Impl.ISA.RV64.Eval.Dup
