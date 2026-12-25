import BtcLean.Impl.ISA.CoreOpcodeImages
import BtcLean.Impl.ISA.CoreSha1Images
import BtcLean.Impl.ISA.CoreTimelockImages
import BtcLean.Impl.ISA.X86.InterpreterLinked

/-!
  # Helper functions of the opcode handlers on x86-64

  The numeric opcodes read a stack element as a number. Several handlers
  push a copy of a byte vector, or check a stack index. The compiler made
  one function of each. SHA1 calls the three functions of its class, and the
  timelock opcodes call two methods of the signature checker.

  Checked claims:
  * The helpers stay mapped during the work of a handler, because writable
    ranges and storage never overlap executable code.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (Session)

/-- The helper functions. -/
inductive Helper where
  /-- The constructor of CScriptNum from a byte vector. -/
  | number
  /-- The push of a copy of a byte vector. -/
  | push
  /-- The check of an index into the stack. -/
  | range
  /-- GenericTransactionSignatureChecker::CheckLockTime. -/
  | lockTime
  /-- GenericTransactionSignatureChecker::CheckSequence. -/
  | sequence
  /-- CSHA1::CSHA1. -/
  | sha1Construct
  /-- CSHA1::Write. -/
  | sha1Write
  /-- CSHA1::Finalize. -/
  | sha1Finalize

/-- The linked address of a helper. -/
def Helper.base : Helper → Word
  | .number => coreAMD64ReadNumberBase
  | .push => coreAMD64StackPushBase
  | .range => coreAMD64StackRangeBase
  | .lockTime => coreAMD64CheckLockTimeBase
  | .sequence => coreAMD64CheckSequenceBase
  | .sha1Construct => coreAMD64Sha1CtorBase
  | .sha1Write => coreAMD64Sha1WriteBase
  | .sha1Finalize => coreAMD64Sha1FinalizeBase

/-- Its machine code. -/
def Helper.image : Helper → Array (BitVec 8)
  | .number => coreAMD64ReadNumber
  | .push => coreAMD64StackPush
  | .range => coreAMD64StackRange
  | .lockTime => coreAMD64CheckLockTime
  | .sequence => coreAMD64CheckSequence
  | .sha1Construct => coreAMD64Sha1Ctor
  | .sha1Write => coreAMD64Sha1Write
  | .sha1Finalize => coreAMD64Sha1Finalize

/-- All helpers are mapped and executable. -/
def StackHelpers (p : Permissions) (m : Memory) : Prop :=
  ∀ k : Helper, Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs : Word} {mine rs : List (Word × Nat)} {k : Nat}

/-- Storage calls and stores to writable ranges preserve the helpers. -/
theorem StackHelpers.keeps (h : StackHelpers p m) (keep : H.Keeps rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : StackHelpers p heap := fun k =>
  ⟨keep.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ ((h k).2.2 i lt).2 (H.usable _ _ free).2.2)
    (fun r mem => (own r mem).apart (h k).2) (h k).1, (h k).2⟩

/-- Stores to writable ranges preserve the helpers. -/
theorem StackHelpers.changes (h : StackHelpers p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : StackHelpers p heap := fun k =>
  ⟨keep.mapped (fun r mem => (own r mem).apart (h k).2) (h k).1, (h k).2⟩

/-- The helpers are mapped at every point of a handler's work. -/
theorem StackHelpers.work (h : StackHelpers p base) (ses : Session p H lib S base fs)
    (work : HeapWork H S base m mine k) : StackHelpers p m :=
  h.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ ses.write

end BtcLean.Impl.ISA.X86.Interpreter
