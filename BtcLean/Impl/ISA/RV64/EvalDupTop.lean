import BtcLean.Impl.ISA.RV64.EvalDupFrame
import BtcLean.Impl.ISA.RV64.EvalDupPrefix

/-!
  # The RV64 OP_DUP call with an occupied stack and unread bytes

  The handler copies the last slot into a temporary before asking
  the insertion helper to grow a full array. The temporary is in
  the interpreter frame, disjoint from the cursor and stack items.

  Checked claims:
  * The insertion point is exactly the end of the occupied array.
  * All preceding items, the top payload and the suffix survive
    the allocation and the inline or bulk copy.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

open Payload.Sequence (Context Inherited protect protectSpan retain)
open StackItems (withItems withRegion)
variable {data stop guard canary : Word}

variable {heap out saved : Memory} {items : StackItems.Items} {count : Nat}

variable {i : Nat} {tail : List UInt8}

/-- The linked copy reaches the growth helper with every original
slot intact and a separate temporary containing exactly the top
payload. The cursor still describes the whole locking suffix. -/
theorem Prefix.growth
    (prefixRun : Prefix p m r (bias + coreRV64EvalScriptBase) sp guard canary data stop s)
    (ctx : Context p live m r bias fn sp guard canary data stop (0x76 :: tail))
    (entries : Inherited p live s.mem r items array (i + 1))
    (size : items.length = i + 1) (last : items[i]? = some (buf, bytes))
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (path : CheckedTrace p ⟨bias + coreRV64EvalScriptBase, r, m⟩ s)
    (lib : Payload.AppendLibrary p live bias fn sp r m bytes.length)
    (runtime : Allocate p (protect live items array (i + 1)) response
      (bias + coreRV64EvalScriptBase) sp bytes.length s)
    (move : 1 < bytes.length → Memmove.Runtime p (protect live items array (i + 1)) fn response) :
    let base := bias + coreRV64EvalScriptBase
    let all := protect live items array (i + 1)
    ∃ ptr t, ToGrowth p all response base fn sp buf ptr bytes.length s t ∧
      t.pc = base + -0x4b752 ∧ t.regs 1 = base + 4752 ∧ t.regs 10 = r 10 ∧
      t.regs 11 = array + word (24 * (i + 1)) ∧ t.regs 12 = sp + 648 ∧
      Held s.regs t.regs ∧ t.regs 27 = stop ∧
      readLE t.mem (sp + 208) 8 = data + 1 ∧ readLE t.mem (sp + 72) 8 = 1 ∧
      ScriptRange t.mem (data + 1) stop tail ∧
      Inherited p live t.mem r items array (i + 1) ∧
      Heap.Fresh all p.readable p.writable 0 0 ptr bytes.length ∧
      Output.Holds t.mem (sp + 648) ptr (ptr + word bytes.length) bytes ∧
      Heap.Preserved all (sp + 648) 24 s.mem t.mem ∧
      (∃ saved, ExitFrame p saved t.mem base sp guard canary r) ∧
      Payload.CopiedReads live r sp m t.mem := by
  obtain ⟨handler, pc, cursor, _, count, _⟩ := prefixRun
  obtain ⟨_, regs, _, _, _, _, _, limit, frame, saved, exit⟩ := handler
  have env := temporaryAtLast ctx entries size last path regs
  have top := regs.1
  have eta : (⟨bias + coreRV64EvalScriptBase + 4600, s.regs, s.mem⟩ : State) = s := by rw [← pc]
  have library : Library p (protect live items array (i + 1)) response bias fn
      (s.regs 2) bytes.length s.mem := by
    intro many
    obtain ⟨⟨image, ex, access, value, aligned⟩, code, cell, low, safe, _⟩ := lib many
    have same := (frame _ _ low safe.1).trans (pending_read _ safe.2)
    exact ⟨⟨path.mapped image ex.2, ex, access, same.trans value, aligned⟩,
      protectSpan code, protectSpan cell, top.symm ▸ safe.1, move many⟩
  obtain ⟨ptr, t, run, fresh, here, link, dst, endPtr, src, held, kept, full⟩ :=
    env.reachGrowth pos bound (by rw [top, eta]; exact runtime) library
  rw [top] at src kept full
  rw [top, eta] at run
  have keep : Heap.Preserved live (sp + 648) 24 s.mem t.mem :=
    fun _ _ span => kept _ _ (protectSpan span)
  have field := slotRead keep ctx.env.caller
  have bytesLive : ScriptRange t.mem data stop (0x76 :: tail) := by
    apply ctx.prog.view.after
    intro j hj
    have fits : j + 1 ≤ (0x76 :: tail).length := hj
    have gap := ctx.prog.script.1.field j 1 fits
    have same := (keep _ _ (ctx.env.script.field j 1 fits)
      (gap.storeField 648 24 (by decide))).trans ((frame _ _
        (ctx.prog.reader.script.1.field j 1 fits) gap).trans
          (pending_read m (ctx.prog.script.2.field j 1 fits)))
    rw [readByte, readByte] at same
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  refine ⟨ptr, t, run, here, link, dst.trans regs.2.2.2.1, ?_, src, held,
    (held _ (by decide)).trans limit, (field _ (by decide) (by decide)).trans cursor,
    (field _ (by decide) (by decide)).trans count, bytesLive.drop (k := 1) (by simp),
    inheritedAfter ctx.copy entries kept, fresh, full, kept,
    ⟨saved, exitAfter ctx.copy exit (run.mapped exit.image exit.exec env.code) keep⟩, ?_⟩
  · rw [Nat.mul_succ, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact endPtr
  intro a n span low high _
  exact (keep a n span (high.storeField 648 24 (by decide))).trans (frame a n low high)

end BtcLean.Impl.ISA.RV64.Eval.Dup
