import BtcLean.Impl.ISA.X86.InterpreterLinked
import BtcLean.Impl.ISA.X86.ScriptHashCallData
import BtcLean.Impl.ISA.X86.ScriptHashInput
import BtcLean.Impl.ISA.X86.ScriptHashPieces
import BtcLean.Impl.ISA.X86.StackFrame

/-!
  # The conditions of a VerifyScript call on x86-64

  These facts hold from the entry to the return. They describe the frame,
  the two scripts, the witness and the status word.

  Checked claims:
  * Every slot of the frame lies on the shared stack.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (Session StackFrame)
open BtcLean.Impl.ISA.X86.Interpreter (Linked)

/-- The guard byte of the empty witness that Core keeps for null
arguments. -/
abbrev witnessGuard : Word := verifyEntry + 7994136#64

/-- The facts that hold during the whole call. The memory `start` is the
one at the entry. -/
structure VerifyFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (fs : Word) (R : VerifyCall) : Prop where
  /-- The storage functions and the stack. -/
  ses : Session p H lib S base fs
  /-- The interpreter is mapped. -/
  linked : Linked p base
  /-- The frame. -/
  frame : StackFrame S 68560 768 R.sp
  /-- The stack guard. -/
  guard : readLE base (fs + 40#64) 8 = R.guard
  /-- The caller is a user program. -/
  user : R.back.toNat < 2 ^ 47
  /-- The status word lies on the shared stack. -/
  errInside : Part (R.err, 4) S
  /-- It is not in the frame. -/
  errApart : Apart R.range (R.err, 4)
  /-- The status pointer is not null. -/
  errSome : R.err ≠ 0
  /-- The unlocking script, also one that is longer than the rules allow. -/
  sig : ScriptInput p H start R.ranges R.sig R.sigData R.sigCode 1048576
  /-- The locking script. -/
  lock : ScriptInput p H start R.ranges R.lock R.lockData R.lockCode
  /-- The witness pointer is not null. -/
  witnessSome : R.witness ≠ 0
  /-- The witness vector can be read. -/
  witnessRead : UserSpan p.readable R.witness 16
  /-- It is in use. -/
  witnessOwned : H.Owned start R.witness 16
  /-- The function does not change it. -/
  witnessClear : ∀ r ∈ R.ranges, Apart r (R.witness, 16)
  /-- It is empty exactly if there are no witness items. -/
  witnessEmpty : readLE start (R.witness + 8#64) 8 = readLE start R.witness 8 ↔ R.items = []
  /-- The empty witness of Core has been initialised. -/
  static : readLE start witnessGuard 1 = 1
  /-- Its guard byte can be read. -/
  staticRead : UserSpan p.readable witnessGuard 1
  /-- The function does not change it. -/
  staticClear : ∀ r ∈ R.ranges, Apart r (witnessGuard, 1)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs : Word} {R : VerifyCall}

/-- The frame is on the shared stack. -/
theorem VerifyFixed.slot (fixed : VerifyFixed p H lib S base start fs R) (o : Word) (n : Nat)
    (fit : (o + 68560#64).toNat + n ≤ 69328) : Part (R.sp + o, n) S :=
  (R.slot o n fit).trans fixed.frame.inside

end BtcLean.Impl.ISA.X86.ScriptHash
