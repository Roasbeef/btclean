import BtcLean.Impl.ISA.X86.NextFailureAccess
import BtcLean.Impl.ISA.X86.ScanChecked

/-!
  # The checked malformed x86-64 OP_SUCCESS scan

  The independent malformed verdict ends an ordinary prefix at a
  truncated push. The live receiver binds the failing index to the
  signed machine cursor before Next constructs the error.

  Checked claims:
  * The scanner reaches the failed cursor without a runtime call.
  * Both error helpers receive their actual linked arguments and can
    read the return PC pushed by CALL.
  * The scanner returns zero, restores the caller and preserves both
    the script and protected reads outside the two stack frames.
-/

namespace BtcLean.Impl.ISA.X86.Scan

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp g data fs : Word} {bytes : List UInt8} {protect : Word → Prop}
  {respond : State → Option State}

/-- The entire stack area supplies both helper links, local error
and receiver spill when the selected name is readable. -/
theorem Access.error (h : Access p sp g data bytes) (op : UInt8)
    (name : UserSpan p.readable (record btcdAMD64OpcodesBase op + 8) 8)
    (len : UserSpan p.readable (record btcdAMD64OpcodesBase op + 16) 8) :
    Next.ErrorAccess p (sp - 8) op := by
  have addr : Next.frame (sp - 8) + 80 = bottom sp + word 88 := by
    simp [bottom, word, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine ⟨name, len, ?_, ?_, ?_, ?_⟩
  · simpa [bottom] using h.write.field 0 8 (by decide)
  · simpa [bottom] using h.read.field 0 8 (by decide)
  · rw [addr]
    exact h.write.field 88 24 (by decide)
  · rw [← (slotAddrs sp).2.2]
    exact h.read.field 128 8 (by decide)

/-- The scanner returns zero to its caller with the original script
and the failed tokenizer's boxed error. -/
def MalformedResult (protect readable : Word → Prop) (r : Nat → Word) (fs : Word)
    (m : Memory) (bytes : List UInt8) (active call t : State) : Prop :=
  let sp := frame (r 4)
  t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 0 = 0 ∧ Keep protect sp m t.mem ∧
  (∀ i, ∀ hi : i < bytes.length, t.mem (r 0 + word i) = bytes[i].toBitVec) ∧
  Rejected protect readable active.mem t.mem (sp + 8) btcdAMD64ErrorITabBase
    (message call.mem (Next.strings call.regs))

/-- The linked scanner reaches the exact failed cursor on a malformed
independent scan and returns zero after the two typed runtime responses.
The original caller and protected reads outside the stack are restored. -/
theorem returns_malformed (h : Access p (frame (r 4)) (r 14) (r 0) bytes)
    (layout : Layout protect (Next.ErrorReadable p) m (frame (r 4)) (r 0) (r 14) bytes.length)
    (names : ∀ op, UserSpan p.readable (record btcdAMD64OpcodesBase op + 8) 8 ∧
      UserSpan p.readable (record btcdAMD64OpcodesBase op + 16) 8)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (low : r 46 = 0) (high : r 47 = 0) (size : r 3 = word bytes.length)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 0 + word i) = bytes[i].toBitVec)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 1).toNat)
    (limit : (r 1).toNat < 2 ^ 63) (invalid : OpSuccessScan.scan bytes = .malformed)
    (runtime : Runtime respond protect (Next.ErrorReadable p) (frame (r 4)) (readLE m (r 4) 8)
      (r 5) (r 0) (r 14) fs bytes (r 1).toNat m) :
    let sp := frame (r 4)
    ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active call u : State)
        (entry : Memory),
      Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
      CheckedTrace p ⟨btcdAMD64ScanBase, r, f, m, fs⟩ active ∧
      active.pc = btcdAMD64NextBase ∧ active.regs 0 = sp + 8 ∧
      ScriptView active.mem (sp + 8) (r 0) bytes i ∧
      FailedAt active.mem (r 0) bytes[i] i bytes.length why ∧ CheckedTrace p active call ∧
      call.mem = store64 entry (Next.frame (sp - 8) - 8) (Next.afterConcat why) ∧
      Next.ConcatArgs entry (Next.frame (sp - 8)) (sp - 8 - 8) (r 14) 0 0 bytes[i] why call.regs ∧
      Next.ViaError p respond why call u ∧
      Returns p u (MalformedResult protect (Next.ErrorReadable p) r fs m bytes active call) := by
  let sp := frame (r 4)
  have first := initial (f := f) (fs := fs) h layout.scan (h.callerRoom layout.stack)
    low high size disabled contents (layout.live (fun _ _ _ _ => rfl))
  obtain ⟨suffix, path, stop⟩ := (OpSuccessScan.scan_eq_iff bytes _).mp invalid
  obtain ⟨args, flags, heap, pos, run, top, tok, tg, lo, hi, keep, saved, link, le, rfl, input⟩ :=
    reach_suffix h layout.scan layout.next.code.1 layout.stack canonical bound fits limit first path
  have lt : pos < bytes.length := by
    by_contra bad
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt bad)] at stop
    exact stop
  rw [List.drop_eq_getElem_cons lt] at stop
  have bad : Token.read bytes[pos] (bytes.drop (pos + 1)) = none := stop
  have same : Keep protect sp m heap := fun a n _ off => keep a n off
  have after : Keep protect sp m (pushedMemory sp heap) :=
    Outside.push same (fun _ _ off => Clear.call off)
  have current := layout.current after
  have service := runtime (bytes.drop pos) args flags heap top tok tg lo hi
    ⟨same, saved, link, pos, le, rfl, input⟩
  have pushed := h.pushed input
  have push := h.push top tok tg lo hi current.code.1 (h.room keep layout.stack)
    (readLE_store64 ..) pushed lt bound fits limit
  obtain ⟨name, len⟩ := names bytes[pos]
  obtain ⟨why, call, entry, cur, cc, out, reason, trace, callMem, actual, calls,
    _, ⟨pc, rs, finalFlags, result, tls⟩, tail, _, ret, back, rsp, _, g', seg, low', high', zero,
    preserved, boxed⟩ :=
    Next.checked_failed_read (f := flags) (fs := fs) push
      (by rw [top]; exact h.error _ name len) (by rw [top, tok]; exact current)
      (by rw [top, tg]; exact service) bad
  dsimp only at back rsp g' seg low' high' zero preserved boxed
  rw [top] at callMem
  rw [top, tg] at actual
  rw [top, tok] at preserved
  rw [tok] at boxed
  rw [top, pushedMemory, readLE_store64] at back
  rw [top, BitVec.sub_add_cancel] at rsp
  subst pc tls
  have stable : Keep protect sp m result :=
    Outside.next after preserved (fun _ _ off => Clear.nested off)
  have base := (saved_after preserved layout.basePtr (.inl rfl)).trans saved
  have caller := (saved_after preserved layout.caller (.inr rfl)).trans link
  have mapped := Outside.mapped stable layout.protectedScan layout.scanText layout.scan
  obtain ⟨before, t, finish, dec, last, ⟨dest, stack, bp, thread, fs', no, mem⟩, _⟩ :=
    returnFalse (f := finalFlags) (fs := fs) h mapped rsp base caller canonical (low'.trans lo)
      (high'.trans hi) zero
  have restored : frame (r 4) + 112 = r 4 + 8 := by
    simp [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine ⟨pos, lt, why, _, call, _, entry, bad, run, rfl, tok, pushed.view, reason, trace,
    callMem, actual, calls, before, t, (tail.tail ret).trans finish, dec, last, dest,
    stack.trans restored, bp, thread.trans (g'.trans tg), fs', no, ?_, ?_, ?_⟩
  all_goals rw [mem]
  · exact stable
  · exact fun j hj => (Outside.byte stable layout.script layout.safe.1 hj).trans (contents j hj)
  · exact boxed

end BtcLean.Impl.ISA.X86.Scan
