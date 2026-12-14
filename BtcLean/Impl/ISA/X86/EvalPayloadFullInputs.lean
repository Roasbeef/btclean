import BtcLean.Impl.ISA.X86.EvalPayloadSpare
import BtcLean.Impl.ISA.X86.EvalPayloadAppendCall
import BtcLean.Impl.ISA.X86.StackCopyGrowthReturn

/-!
  # A full x86-64 stack enters the linked copy helper

  The post-read interpreter has a positive depth, equal finish and limit
  pointers and a nonempty reader. Its allocation is separate from the old
  stack payloads the caller keeps live across the release.

  Checked claims:
  * The full-stack branch passes the true end iterator and reader vector.
  * The pushed return word leaves the old array and reader intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays afterMove)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs canary stack old array ptr buf a : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token} {n d cap k : Nat}
  {s t u : State} {response : State → Option State}

/-- The interpreter is ready to grow a nonempty stack. The caller's live
regions include the current reader and any old payloads to be retained,
and exclude the old header allocation that the helper will release. -/
structure FullInputs (p : Permissions) (live : Word → Prop) (m : Memory)
    (bias sp low fs canary stack old buf : Word) (d cap : Nat) (bytes : List UInt8) : Prop where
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
  /-- The reader holds the current payload at its actual capacity. -/
  reader : Output.Holds m (sp + 288#64) buf (buf + word cap) bytes
  /-- The payload is legal and fits in the reader allocation. -/
  size : 0 < bytes.length ∧ bytes.length ≤ 520 ∧ bytes.length ≤ cap
  /-- The reader's bytes stay live and separate from the helper's writes. -/
  source : UserSpan p.readable buf bytes.length ∧ Span live buf cap ∧
    DisjointRead (low + 16) 120 buf cap ∧ DisjointRead stack 24 buf cap

/-- Only a growth call reached from this dispatch requires its allocation,
conditional copy and sized release contracts. -/
def FullRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old buf : Word) (d n : Nat) (s : State) : Prop :=
  ∀ call, CheckedTrace p s call →
    AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack (s.regs 12)
      (spareSlot old d) s.mem call →
    StackCopy.GrowthRuntime p (beforeMove live old d) response bias fn (low + 16) d n call ∧
    StackCopy.GrowRelease p live response (bias + coreAMD64StackCopyBase) fn (low + 16)
      old buf d n call

/-- The post-read push path reaches the copy helper with the current end
iterator and exact source vector in the linked argument registers. -/
theorem FullInputs.call (env : FullInputs p live m bias sp low fs canary stack old buf
    d cap token.data) (top : r 4 = sp) (bp : r 5 = sp + 1840) (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (opcode : readLE m (sp + 180#64) 4 = word token.opcode.toNat)
    (parse : Script.Token.read op tail = some (token, rest)) :
    let base := bias + coreAMD64EvalScriptBase
    CheckedArrives p ⟨base + 533, r, f, m, fs⟩
      (AppendCall base sp low fs stack (r 12) (spareSlot old d) m) := by
  obtain ⟨_, flags, enter, rsp, fp, saved, code, exec, write, target⟩ :=
    dispatch (r := fun _ => stack) (f := f) env.image env.exec env.frame.1 env.caller
      top bp success version active opcode (push parse env.size.1) env.reader env.size.2.1
  obtain ⟨_, t, run, pc, seg, cur, frame, main, dst, atEnd, src, obj, state⟩ :=
    Eval.Copy.callCopyFull (f := flags) (fs := fs) code rsp fp env.caller.depth env.frame.1
      write env.minimal env.arg env.src env.caller.output.2.1 env.head target exec
  exact ⟨(env.exec.2 533 (by decide +kernel)).1, t, enter.trans run, pc, seg, cur, frame,
    main, dst, atEnd, src, obj.trans saved, state⟩

/-- The pushed link lies above the helper frame and outside the old array. -/
theorem FullInputs.oldLink
    (env : FullInputs p live m bias sp low fs canary stack old buf d cap bytes) :
    DisjointRead (low + 128#64) 8 old (24 * d) := by
  have h := (env.storage.apart env.caller.frame).flip.storeField 112 8 (by decide)
  rw [BitVec.add_assoc] at h
  exact h

end BtcLean.Impl.ISA.X86.Eval.Payload
