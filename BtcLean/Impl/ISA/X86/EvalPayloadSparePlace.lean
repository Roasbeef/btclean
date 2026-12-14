import BtcLean.Impl.ISA.X86.EvalPayloadSpareResult

/-!
  # The x86-64 in-place append reaches the stack-size test

  No further runtime calls are needed after copying. Checked instructions
  read the old stack header, publish the new item and reload the empty
  alternate iterators before computing the combined count.

  Checked claims:
  * Publication produces the precise main stack and the updated depth.
  * The interpreter retains the post-read byte cursor.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {regs : Nat → Word} {base bias fn sp fs buf ptr array stack a : Word} {bytes : List UInt8}
  {token : Script.Token} {d count cap : Nat} {s t u : State} {response : State → Option State}

/-- The main depth and both empty alternate iterators are ready for
the linked stack-size check, with frame and script registers intact. -/
def SpareReady (base sp fs script : Word) (d : Nat) (t : State) : Prop :=
  t.pc = base + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
    t.regs 2 = word (d + 1) ∧ t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 12 = script

/-- The cursor still points past the complete token, including its length prefix. -/
theorem SpareStack.position (result : SpareStack live sp stack array buf ptr d count cap
    m out token.data)
    (env : SpareInputs p live m bias sp stack array buf d count cap token.data)
    (cursor : readLE m (sp + 184#64) 8 = a + word token.byteSize) :
    readLE out (sp + 184#64) 8 = a + word token.byteSize :=
  (result.effects.frame env 184 8 (by decide) (DisjointRead.atOffsets sp (by decide))).trans cursor

/-- The copied payload becomes a new top item. The original array is still
in place when the caller reaches the combined stack-size check. -/
theorem sparePlace {script : Word}
    (env : SpareInputs p live m bias sp stack array buf d count cap bytes)
    (run : SpareCalls p (spareLive live array count) response bias fn sp buf ptr bytes.length s t)
    (same : s.mem = m)
    (alloc : DataAllocation (spareLive live array count) p ptr bytes.length)
    (filled : SpareFilled (spareLive live array count) (spareBase bias) sp fs
      (spareSlot array d) script ptr m bytes t) :
    ∃ u, CheckedTrace p t u ∧
      SpareReady (bias + coreAMD64EvalScriptBase) sp fs script d u ∧
      SpareStack live sp stack array buf ptr d count cap m u.mem bytes := by
  obtain ⟨pc, regs, flags, heap, tls⟩ := t
  obtain ⟨place, seg, held, top, reg, keep, item, data⟩ := filled
  dsimp only at place seg held top reg keep item data
  subst pc tls
  obtain ⟨image, ex, text⟩ := env.handler
  have code := run.mapped (same ▸ image) ex text
  have safe := keep.before env
  have head := env.head.after (out := heap) fun i hi =>
    safe _ _ (env.object.2.2.1.field i 8 hi) (env.object.2.2.2.2.field i 8 hi)
  have field (i : Nat) (fits : i + 8 ≤ 1848) :=
    safe _ _ (env.frame.2.2.field i 8 fits) ((spareLink sp).field i 8 fits)
  have next : spareBase bias + -410 = bias + coreAMD64EvalScriptBase + 684 := by
    rw [spareBase, BitVec.add_assoc]
    rfl
  have target : (spareBase bias + -410).toNat < 2 ^ 47 := by
    rw [next]
    exact (env.exec.2 684 (by decide +kernel)).1
  obtain ⟨_, u, path, addr, seg, mem, rsp, bp, depth, alt, last, obj⟩ :=
    sparePublish (f := flags) (fs := fs) (m := heap) (d := d) code top held reg
      env.frame.1 env.frame.2.1 ((field 160 (by decide)).trans env.arg)
      ((field 320 (by decide)).trans env.alt.1) ((field 328 (by decide)).trans env.alt.2)
      env.object.1 env.object.2.1 env.slot.1 head rfl (env.slot.2 env.frame.2.2)
      (env.slot.2 env.object.2.2.1) env.object.2.2.2.1 (by have := env.depth.2; omega)
      target ex
  refine ⟨u, path, ⟨addr.trans next, seg, rsp, bp, depth, alt, last, obj⟩, ?_⟩
  rw [mem]
  exact spareResult env alloc keep head item data

end BtcLean.Impl.ISA.X86.Eval.Payload
