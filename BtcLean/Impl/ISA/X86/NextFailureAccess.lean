import BtcLean.Impl.ISA.X86.NextPublishAccess
import BtcLean.Impl.ISA.X86.NextBoxAccess
import BtcLean.Impl.ISA.X86.Failure

/-!
  # Checked x86-64 returns for failed token reads

  A malformed push calls concatstring4 and convT before publishing the
  error. The two typed runtime responses supply the string and boxed
  value. Next selects the failure reason and returns false.

  Checked claims:
  * The instruction traces reach the string call, build the local
    error and return through the original link after both responses.
  * The receiver has an incremented ordinal and non-nil boxed error.
    Its cursor, opcode pointer and payload slice header are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

/-- A malformed push reads the opcode name, saves two return links,
writes the three-word value and reloads its receiver. -/
structure ErrorAccess (p : Permissions) (sp : Word) (op : UInt8) : Prop where
  /-- The opcode name pointer is readable. -/
  name : UserSpan p.readable (record btcdAMD64OpcodesBase op + 8) 8
  /-- The name length is readable. -/
  len : UserSpan p.readable (record btcdAMD64OpcodesBase op + 16) 8
  /-- Both runtime calls push their links to this slot. -/
  save : UserSpan p.writable (frame sp - 8) 8
  /-- Each runtime helper reads the return address pushed by CALL. -/
  link : UserSpan p.readable (frame sp - 8) 8
  /-- The local copy of the error fits in three words. -/
  write : UserSpan p.writable (frame sp + 80) 24
  /-- The caller reloads the receiver after conversion. -/
  spill : UserSpan p.readable (frame sp + 120) 8

variable {p : Permissions} {r : Nat → Word} {m : Memory} {fs data : Word} {f : Flags}
  {bytes : List UInt8} {pos cap : Nat} {lt : pos < bytes.length}
  {protect : Word → Prop} {respond : State → Option State}

/-- A failed read at the current cursor returns false through checked
instructions and exactly two typed runtime responses. The boxed error
matches the chosen message and protected reads survive outside the
tokenizer frame, incoming receiver slot and receiver. -/
theorem checked_failed_read (h : PushAccess p r m data bytes pos cap lt)
    (access : ErrorAccess p (r 4) bytes[pos])
    (layout : ErrorLayout protect (ErrorReadable p) m (r 4) (r 0))
    (runtime : ErrorRuntime respond protect (ErrorReadable p)
      ⟨btcdAMD64NextBase, r, f, m, fs⟩
      (frame (r 4)) (r 4 - 8) (r 14) fs)
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    ∃ why s entry cur cc heap, FailedAt m data bytes[pos] pos bytes.length why ∧
      CheckedTrace p ⟨btcdAMD64NextBase, r, f, m, fs⟩ s ∧
      s.mem = store64 entry (frame (r 4) - 8) (afterConcat why) ∧
      ConcatArgs entry (frame (r 4)) (r 4 - 8) (r 14) 0 0 bytes[pos] why s.regs ∧
      ViaError p respond why s ⟨afterBox why, cur, cc, heap, fs⟩ ∧
      Returns p ⟨afterBox why, cur, cc, heap, fs⟩ (fun t =>
        t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
        t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
        (writes (r 4) (r 0)).Preserves protect m t.mem ∧
        Rejected protect (ErrorReadable p) m t.mem (r 0) btcdAMD64ErrorITabBase
          (message s.mem (strings s.regs))) := by
  obtain ⟨why, err, reason, prefixPath, atErr, _, s, call, pc, seg, mem, args⟩ :=
    checked_concat h f fs access.name access.len access.save bad
  have path := prefixPath.trans call
  rw [h.zero.1, h.zero.2] at args
  obtain ⟨first, names, text, boxSafe⟩ :=
    layout.atConcat atErr mem h.spill.2.1.2.2.1 h.safe.2.2.1
  obtain ⟨⟨q, cur, cc, heap, segment⟩, calls, dest, sp, _, thread, segEq, l, hi, keep, value⟩ :=
    checked_box_of_concat h.entry.text access.save access.link access.write runtime path pc seg
      mem args
      names layout.data (layout.concat.after first) (layout.code.after first)
      (layout.box.after first) layout.code.2.1 layout.box.2.1 layout.localArea layout.access
      layout.nested text boxSafe
  dsimp only at dest sp thread segEq l hi keep value
  subst q segment
  rw [mem] at keep
  obtain ⟨old, all, back, ptr⟩ :=
    layout.afterConversion atErr keep h.link.1 h.spill.1 h.recordSlot.1
  have off := (all _ _ layout.barrier layout.flag).trans h.input.disabled
  obtain ⟨before, t, tail, dec, last, ra, rsp, out, g, base, ll, hh, no, memory, installed⟩ :=
    checked_publish_error cur cc heap fs why (r 0) (readLE m (r 4) 8) (r 4) (r 5)
      (layout.code.after all) h.entry.text h.write h.text h.entry.saved h.entry.link
      h.canonical h.link.1.flip layout.ret sp back
      (all _ _ layout.caller (caller_away layout.ret)) ptr h.flag access.spill h.barrier off
  refine ⟨why, s, err.mem, cur, cc, heap, reason, path, mem, args, calls, before, t,
    tail, dec, last, ra, rsp, out, g.trans thread, base, ll.trans (l.trans h.zero.1.symm),
    hh.trans (hi.trans h.zero.2.symm), no, ?_, ?_⟩
  · intro a n stable away
    rw [memory]
    exact (setError_framed _ _ _ _ _ _ away.2.2).trans (all a n stable away)
  · have bump : Attempted (r 0) m (advanced r m) :=
      attempted _ _ _ _ _ h.link.1 (advanced_ordinal r m)
    exact bump.reject old layout.receiver value memory installed

end BtcLean.Impl.ISA.X86.Next
