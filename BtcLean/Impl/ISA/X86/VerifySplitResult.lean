import BtcLean.Impl.ISA.X86.VerifySplitPrior
import BtcLean.Impl.ISA.X86.VerifyStackTest

/-!
  # The stack and saved inputs after split execution

  The occupied prefix contains first the unlocking payload and
  then the locking payload. The verifier tests the second slot.
  With witness validation disabled its selected pointer is saved
  but the contents of that vector are immaterial.

  Checked claims:
  * The top test follows the actual interpreter RET and reads the
    last item's bytes.
  * The saved flags select neither template.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

variable {payload : List UInt8} {array address : Word}

open Eval.Payload

/-- The locking script returns a two-item stack in order,
independently of the opcode that produced the second item. -/
abbrev LockPair (p : Permissions) (live : Word → Prop)
    (bias sp low fs err ptr array address : Word)
    (payload bytes : List UInt8) (s t : State) : Prop :=
  Sequence.Success p live s.regs sp low fs err (bias + coreAMD64VerifyScriptBase + 523)
    array 2 [(ptr, payload), (address, bytes)] s.mem t

/-- Both returned items belong to the stack identified by the
locking call, including all 48 bytes of the array. -/
theorem LockPair.main
    (done : LockPair p live bias sp low fs (r 9) ptr array address payload bytes s t)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s) :
    MainStack p live t.mem sp array 2 [(ptr, payload), (address, bytes)] := by
  obtain ⟨_, _, _, _, header, fits, stored, _⟩ := done
  rw [call.2.2.2.2.2.1] at header
  exact ⟨by simp, fits, header, stored⟩

/-- The top test scans the second item through its returned
header on the main stack. -/
theorem LockPair.test
    (done : LockPair p live bias sp low fs (r 9) ptr array address payload bytes s t)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (mapped : Mapped (bias + coreAMD64VerifyScriptBase) truthCode t.mem)
    (bound : bytes.length ≤ 520)
    (ex : UserSpan p.executable (bias + coreAMD64VerifyScriptBase) truthCode.size) :
    CheckedArrives p t (TopChoice (bias + coreAMD64VerifyScriptBase) sp fs (r 9) array
      (array + 48) t.mem (Script.castToBool bytes)) := by
  have h := done.main call
  obtain ⟨pc, regs, flags, heap, seg⟩ := t
  obtain ⟨_, _, top, bp, status, _⟩ := call
  obtain ⟨ret, thread, ⟨rsp, _, rbp, _, _, _, errReg⟩, ok, _⟩ := done
  dsimp only at ret thread rsp rbp errReg ok mapped h ⊢
  subst pc seg
  rw [top, BitVec.add_assoc] at rsp
  exact h.test (items := [(ptr, payload)]) (ptr := address) (bytes := bytes)
    mapped read write rsp (rbp.trans bp) (errReg.trans status) ok bound ex

/-- The observed interpreter return carries two live items in
chronological order and the stack header points at the new array. -/
theorem SplitPushed.main
    (done : SplitPushed p live response bias move sp low fs (r 9) fresh ptr array address
      payload bytes s t)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s) :
    MainStack p live t.mem sp array 2 [(ptr, payload), (address, bytes)] :=
  LockPair.main done.2 call

/-- The verifier scans the locking payload at the top of the
new array, even if the earlier item has different truth. -/
theorem SplitPushed.test
    (done : SplitPushed p live response bias move sp low fs (r 9) fresh ptr array address
      payload bytes s t)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (mapped : Mapped (bias + coreAMD64VerifyScriptBase) truthCode t.mem)
    (bound : bytes.length ≤ 520)
    (ex : UserSpan p.executable (bias + coreAMD64VerifyScriptBase) truthCode.size) :
    CheckedArrives p t (TopChoice (bias + coreAMD64VerifyScriptBase) sp fs (r 9) array
      (array + 48) t.mem (Script.castToBool bytes)) :=
  LockPair.test done.2 call read write mapped bound ex

/-- The locking interpreter preserves the disabled flags, original
arguments and empty backup while replacing the main stack. -/
theorem SplitCall.disabled {empty : Bool}
    (old : SplitCall p live base sp low fs canary r m fresh ptr payload s)
    (off : r 1 = 0) (same : Fixed s.mem t.mem sp)
    (stack : MainStack p live t.mem sp array 2 [(ptr, payload), (address, bytes)]) :
    TemplateInputs p t.mem sp (r 6) (witness base (r 2)) array (array + 48)
      false false empty ∧ Backup t.mem sp := by
  have head := stack.header
  have endPtr := head.2.1
  rw [BitVec.add_assoc] at endPtr
  have backup : Backup s.mem sp := by
    have h := old.backup
    simp only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h
  refine ⟨⟨?_, ?_, ?_, ?_, head.1, endPtr, ?_, by simp, by simp⟩, same.backup backup⟩
  · exact (same _ _ (by decide) (by decide) (by decide) (by decide)).trans old.inputs.2.1
  · rw [same _ _ (by decide) (by decide) (by decide) (by decide), old.bit]
    rfl
  · rw [same _ _ (by decide) (by decide) (by decide) (by decide), old.inputs.2.2.2.1, off]
    rfl
  · rw [same _ _ (by decide) (by decide) (by decide) (by decide), old.inputs.2.2.2.1, off]
    rfl
  exact (same _ _ (by decide) (by decide) (by decide) (by decide)).trans old.selected

end BtcLean.Impl.ISA.X86.Verify
