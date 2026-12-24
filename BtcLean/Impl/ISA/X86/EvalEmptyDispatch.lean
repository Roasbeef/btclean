import BtcLean.Impl.ISA.X86.EvalPayloadFull
import BtcLean.Impl.ISA.X86.StackCopyEmptyGrowth

/-!
  # An empty push enters the x86-64 growth helper on a full stack

  The interpreter's reader reports a zero length. Its buffer may still
  have the capacity of an earlier push, or be null when no push had a
  payload. The insertion needs no fact about the buffer's storage.

  Checked claims:
  * A bounded push opcode selects the linked helper at the end iterator.
  * The helper receives equal source cursors and all its resources.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m : Memory} {f : Flags}
  {r : Nat → Word} {bias sp low fs canary stack old array buf script : Word}
  {op : UInt8} {d cap : Nat} {s t u : State} {response : State → Option State}

/-- The interpreter is ready to append an empty item to a full nonempty
stack. Only the reader's three pointers matter, not its storage. -/
structure NullInputs (p : Permissions) (live : Word → Prop) (m : Memory)
    (bias sp low fs canary stack old buf : Word) (d cap : Nat) : Prop where
  /-- The linked interpreter is mapped. -/
  image : Mapped (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript m
  /-- The interpreter image is executable. -/
  exec : UserSpan p.executable (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- The runtime keeps the linked interpreter. -/
  text : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- The helper has its frame, executable images and stack object. -/
  caller : Eval.Copy.Resources p live m (spareBase bias) sp low stack fs canary
  /-- The release target is the pinned sized delete. -/
  release : Span live (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size ∧
    Mapped (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete m ∧
    UserSpan p.executable (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size
  /-- The interpreter frame is accessible and outside the main stack object. -/
  frame : UserSpan p.readable sp 1848 ∧ UserSpan p.writable sp 1848 ∧
    Span live sp 1856 ∧ DisjointRead stack 24 sp 1856
  /-- The argument slot names the main stack. -/
  arg : readLE m (sp + 160#64) 8 = stack
  /-- The source argument slot names the temporary data vector. -/
  src : readLE m (sp + 136#64) 8 = sp + 288#64
  /-- Minimal-push policy is disabled. -/
  minimal : (readLE m (sp + 68#64) 4).truncate 32 = 0
  /-- The alternate stack has two null iterators. -/
  alt : readLE m (sp + 320#64) 8 = 0 ∧ readLE m (sp + 328#64) 8 = 0
  /-- The current capacity equals the represented depth. -/
  head : Output.Header m stack old (spareSlot old d) (spareSlot old d)
  /-- The existing allocation holds exactly the old headers. -/
  storage : DataAllocation live p old (24 * d)
  /-- The prior stack is nonempty and has passed the depth limit. -/
  depth : 0 < d ∧ d ≤ 1000
  /-- The reader's start and end pointers coincide. -/
  reader : Output.Holds m (sp + 288#64) buf (buf + word cap) []

/-- A successful empty read reaches the copy helper with the current end
iterator and the empty source vector in the argument registers. -/
theorem NullInputs.call (env : NullInputs p live m bias sp low fs canary stack old buf d cap)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (opcode : readLE m (sp + 180#64) 4 = word op.toNat) (push : op.toNat ≤ 78) :
    let base := bias + coreAMD64EvalScriptBase
    CheckedArrives p ⟨base + 533, r, f, m, fs⟩
      (AppendCall base sp low fs stack (r 12) (spareSlot old d) m) := by
  obtain ⟨_, flags, enter, rsp, fp, saved, code, exec, write, target⟩ :=
    dispatch (token := ⟨op, []⟩) (r := fun _ => stack) (f := f) env.image env.exec env.frame.1
      env.caller top bp success version active opcode push env.reader (Nat.zero_le _)
  obtain ⟨_, t, run, pc, seg, cur, frame, main, dst, atEnd, src, obj, state⟩ :=
    Eval.Copy.callCopyFull (f := flags) (fs := fs) code rsp fp env.caller.depth env.frame.1
      write env.minimal env.arg env.src env.caller.output.2.1 env.head target exec
  exact ⟨(env.exec.2 533 (by decide +kernel)).1, t, enter.trans run, pc, seg, cur, frame,
    main, dst, atEnd, src, obj.trans saved, state⟩

/-- The copy helper's entry resources and end iterator follow from
the dispatch and the caller's represented stack. -/
theorem NullInputs.helper
    (env : NullInputs p live m bias sp low fs canary stack old buf d cap)
    (same : s.mem = m) (path : CheckedTrace p s t)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack script
      (spareSlot old d) m t) :
    StackCopy.GrowthInputs p live t.mem t.regs bias low fs canary old d ∧
      readLE t.mem (t.regs 2 + 8) 8 = readLE t.mem (t.regs 2) 8 := by
  obtain ⟨_, _, top, _, _, dst, last, src, _, state⟩ := call
  have key : readLE t.mem (fs + 40) 8 = readLE s.mem (fs + 40) 8 := by
    rw [same, state, pushLink_read env.caller.key.2.2.2.1]
  refine ⟨⟨?_, ?_, ?_, ?_, ⟨?_, last⟩, env.storage, env.depth⟩, ?_⟩
  · rw [top, dst, show low + 128#64 + 8 = sp by rw [env.caller.depth, BitVec.add_assoc]; rfl]
    exact Eval.Copy.Resources.after (same ▸ env.caller) path key
  · rw [state, top, pushLink, Scan.read_eight, BitVec.add_assoc _ 1094 1017]
    exact (env.exec.2 2111 (by decide +kernel)).1
  · exact ⟨env.release.1, Eval.preserve path (same ▸ env.release.2.1) env.release.2.2,
      env.release.2.2⟩
  · rw [src, dst]
    exact ⟨env.frame.2.2.1.field 288 24 (by decide), Spend.xSlot env.frame.1 (by decide),
      ((above env.caller.depth).storeField 16 112 (by decide)).field 288 24 (by decide),
      env.frame.2.2.2.field 288 24 (by decide)⟩
  · rw [state, dst]
    exact env.head.after fun i hi => pushLink_read (env.caller.output.2.2.2.field i 8 hi) _
  have kept := env.reader.1.after (out := t.mem) fun i hi => by
    rw [state]
    exact pushLink_read (((above env.caller.depth).field 288 24 (by decide)).field i 8 hi) _
  rw [src, kept.1, kept.2.1]
  exact BitVec.add_zero _

end BtcLean.Impl.ISA.X86.Eval.Payload
