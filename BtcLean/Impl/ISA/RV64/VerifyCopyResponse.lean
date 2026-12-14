import BtcLean.Impl.ISA.RV64.VerifyCopySource
import BtcLean.Impl.ISA.RV64.VerifyCopyStart

/-!
  # From a numeric stack to its second RV64 copy request

  The runtime responds only to the reached operator new call.
  Fresh storage must avoid the next interpreter frame, but an
  allocator may use the retired frame for private saves.

  Checked claims:
  * The input's original byte and header supply the source cursors.
  * The verifier initializes the returned vector and reaches
    operator new again, now with size one and link at offset 772.
  * The caller retains its register saves, both original vector
    headers and all protected reads.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (owned own Success Both ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh dst a : Word} {count n k : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t u : State}

/-- An allocator return restores all the verifier arguments
that are live between the two interpreter calls. -/
theorem Live.resumed (h : Live r sp guard s.regs) (back : GetOp.Resumes live s t) :
    Live r sp guard t.regs := by
  obtain ⟨stack, gp, tp, err, flags, sig, check, pk, key⟩ := h
  exact ⟨(back.2.1 2 (by decide)).trans stack, (back.2.1 3 (by decide)).trans gp,
    (back.2.1 4 (by decide)).trans tp, (back.2.1 8 (by decide)).trans err,
    (back.2.1 9 (by decide)).trans flags, (back.2.1 19 (by decide)).trans sig,
    (back.2.1 20 (by decide)).trans check, (back.2.1 23 (by decide)).trans pk,
    (back.2.1 24 (by decide)).trans key⟩

/-- The second allocation request targets the linked allocator with
a one-byte size. The source is intact and the new header is clear. -/
def CopyPayloadRequest (p : Permissions) (live : Word → Prop) (bias sp low guard canary : Word)
    (r : Nat → Word) (m : Memory) (n : Nat) (buf fresh dst : Word) (u : State) : Prop :=
  u.pc = bias + coreRV64OperatorNewBase ∧
  Text.Mapped u.pc coreRV64OperatorNew u.mem ∧ TextAccess p u.pc coreRV64OperatorNew.size ∧
  u.regs 1 = bias + coreRV64VerifyScriptBase + 772 ∧ u.regs 10 = 1 ∧
  Live r sp guard u.regs ∧ u.regs 25 = 1 ∧ u.regs 21 = dst ∧ u.regs 26 = sp + 56 ∧
  u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
  u.regs 22 = fresh ∧ u.regs 27 = fresh + 24 ∧ readLE u.mem (sp + 16) 8 = dst ∧
  Output.Header u.mem dst 0 0 0 ∧ CopySource live sp low canary r m n buf fresh u.mem

/-- The allocator at both stack copy sites is the same linked
operator new that allocated the original item. -/
theorem Numeric.allocator (num : Numeric p live m (bias + coreRV64EvalScriptBase)
    sp low guard canary r n) :
    Span live (bias + coreRV64OperatorNewBase) coreRV64OperatorNew.size ∧
    DisjointRead (child sp) 1744 (bias + coreRV64OperatorNewBase) coreRV64OperatorNew.size := by
  have addr : bias + coreRV64OperatorNewBase =
      bias + coreRV64EvalScriptBase + 1318 + -0x1a28 + 0x210bc0 := by
    simp only [BitVec.add_assoc]
    rfl
  rw [addr]
  exact ⟨num.move.alloc.span, num.allocSafe.2.1⟩

/-- A successful vector allocation leads to a one-byte request
at the same linked allocator with the original number intact. -/
theorem copyPayloadNumber
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (frame : Span live sp 720) (pos : 0 < n) (bound : n ≤ 16)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (body : Span live (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (call : CopyRequest p live bias sp low guard canary r m n buf fresh s)
    (reply : GetOp.Resumes (betweenCalls (sourceLive live buf fresh) sp) s t)
    (alloc : StackMove.Allocation (sourceLive live buf fresh) p (t.regs 10)) :
    CheckedArrives p t
      (CopyPayloadRequest p live bias sp low guard canary r m n buf fresh (t.regs 10)) := by
  obtain ⟨pc, rs, mem⟩ := t
  obtain ⟨addr, image, exec, link, _, args, stack, witness, src, stop,
    flag, length, empty, saved, header, holds, keep⟩ := call
  have back := reply.1.trans link
  dsimp only at back alloc ⊢
  subst pc
  rw [addr] at image exec
  have restore := reply.2.1
  have source : rs 22 = fresh := (restore 22 (by decide)).trans src
  have finish : rs 27 = fresh + 24 := (restore 27 (by decide)).trans stop
  have more : rs 27 ≠ rs 22 := by
    rw [finish, source]
    intro eq
    have diff : fresh + 24 - fresh = (24 : Word) := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [eq, BitVec.sub_self] at diff
    contradiction
  have includeLive {a : Word} {k : Nat} (h : Span live a k) :
      Span (sourceLive live buf fresh) a k := h.mono (fun _ x => .inl (.inl x))
  obtain ⟨mapped, ex, safe⟩ := loaded.verdictText
  have code := Protected.ofText num.number.write ex body safe
  have current := reply.2.2.mapped (betweenSpan (includeLive body) safe.2.1)
    (code.mapped keep mapped)
  have small : DisjointRead sp 24 (bias + coreRV64VerifyScriptBase) verdictCode.size :=
    fun i hi => le_trans (by decide : 24 ≤ 720) (safe.1 i hi)
  have away : DisjointRead sp 24 fresh 24 :=
    fun i hi => le_trans (by decide : 24 ≤ 720) (positiveApart item frame i hi)
  have original : Span (sourceLive live buf fresh) fresh 24 := elementSpan item
  have still := betweenSpan original (positiveApart item num.reserved.frame)
  have initial : readLE mem fresh 8 = buf :=
    (reply.2.2.read (by simpa using still.field 0 8 (by decide))).trans holds.1.1
  have endPtr : readLE mem (fresh + 8) 8 = buf + 1 := by
    have size : (Script.ScriptNum.encode n).length = 1 := by
      interval_cases n <;> decide +kernel
    have last := holds.1.2.1
    rw [size] at last
    exact (reply.2.2.read (still.field 8 8 (by decide))).trans last
  have aligned : sp.toNat % 8 = 0 := by have := frames.2.2.1; omega
  have srcAligned : fresh.toNat % 8 = 0 := by have := item.2.2.1; omega
  have dstAligned : (rs 10).toNat % 8 = 0 := by have := alloc.2.2.1; omega
  have currentArgs : Live r sp guard rs := args.resumed reply
  obtain ⟨u, path, target, ret, size, live', len, ptr, stable, zero, slot, _, _, writes⟩ :=
    startCopyPayload (n := 1) (regs := rs) current small (alloc.apart (includeLive body))
      frames.2.1 aligned currentArgs more (source.symm ▸ item.1.2.1) (source.symm ▸ srcAligned)
      (source.symm ▸ away) (alloc.apart (includeLive frame)) (source.symm ▸ alloc.apart original)
      alloc.2.1 dstAligned (by decide) (by decide) (source.symm ▸ initial) (source.symm ▸ endPtr) ex
  have key : u.pc = bias + coreRV64OperatorNewBase := by
    rw [target, BitVec.add_assoc]
    rfl
  have originalSource : CopySource live sp low canary r m n buf fresh s.mem :=
    ⟨flag, length, empty, saved, header, holds, keep⟩
  have effect : Heap.Preserved (betweenCalls (sourceLive live buf fresh) sp)
      (sp + 16) 8 s.mem u.mem := by
    intro a k old sep
    have protect : Span (sourceLive live buf fresh) a k := old.mono (fun _ h => h.1)
    exact (writes _ _ (alloc.apart protect)).trans
      ((sep.read_store _ _).trans (reply.2.2.read old))
  refine ⟨u, path, key, ?_, key.symm ▸ exec, ret, size, live', len, ptr,
    (stable 26 (by decide)).trans ((restore 26 (by decide)).trans stack),
    (stable 18 (by decide)).trans ((restore 18 (by decide)).trans witness),
    (stable 22 (by decide)).trans source, (stable 27 (by decide)).trans finish,
    slot, zero, originalSource.after pos bound frame num.reserved.frame byte item effect⟩
  rw [key]
  obtain ⟨span, gap⟩ := num.allocator
  exact path.mapped (reply.2.2.mapped (betweenSpan (includeLive span) gap) image) exec.2

end BtcLean.Impl.ISA.RV64.Verify
