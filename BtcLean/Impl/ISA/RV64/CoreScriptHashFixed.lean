import BtcLean.Impl.ISA.RV64.CoreEvalFixed
import BtcLean.Impl.ISA.RV64.CoreScriptHashCallData
import BtcLean.Impl.ISA.RV64.CoreScriptHashInput

/-!
  # What VerifyScript expects from its caller on RV64

  The scripts, the witness and the status word are the caller's. The status
  word lies on the shared stack above the frame.

  Checked claims:
  * Every slot of the frame lies on the shared stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages
open CoreEval (Linked StaticWord thirdAt third spanAt spanThird mostAt most)
open CoreSpend hiding Linked

/-- The facts that hold during the whole call. The memory `start` is the
one at the entry. -/
structure VerifyFixed (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (R : VerifyCall) : Prop where
  /-- The storage functions and the stack. -/
  ses : Session p H lib S base R.cell
  /-- The interpreter is mapped. -/
  linked : Linked p base
  /-- The frame. -/
  frame : StackFrame S 68496 720 R.sp
  /-- The stack guard. -/
  guard : readLE base R.cell 8 = R.guard
  /-- The return address is even. -/
  even : R.back.toNat % 2 = 0
  /-- The status word lies on the shared stack. -/
  errInside : Part (R.err, 4) S
  /-- It is not in the frame. -/
  errApart : Apart R.range (R.err, 4)
  /-- The status pointer is not null. -/
  errSome : R.err ≠ 0
  /-- The status word is aligned. -/
  errEven : R.err.toNat % 4 = 0
  /-- The unlocking script, also one that is longer than the rules allow. -/
  sig : ScriptInput p H start R.ranges R.sig R.sigData R.sigCode 1048576
  /-- The locking script. -/
  lock : ScriptInput p H start R.ranges R.lock R.lockData R.lockCode
  /-- The witness pointer is not null. -/
  witnessSome : R.witness ≠ 0
  /-- The witness vector is aligned. -/
  witnessEven : R.witness.toNat % 8 = 0
  /-- It can be read. -/
  witnessRead : Span p.readable R.witness 16
  /-- It is in use. -/
  witnessOwned : H.Owned start R.witness 16
  /-- The function does not change it. -/
  witnessClear : ∀ r ∈ R.ranges, Apart r (R.witness, 16)
  /-- It is empty exactly if there are no witness items. -/
  witnessEmpty : readLE start (R.witness + 8#64) 8 = readLE start R.witness 8 ↔ R.items = []
  /-- The empty witness of Core has been initialised. -/
  static : readLE start coreRV64WitnessGuard 1 = 1
  /-- Its guard byte can be read. -/
  staticRead : Span p.readable coreRV64WitnessGuard 1
  /-- The function does not change it. -/
  staticClear : ∀ r ∈ R.ranges, Apart r (coreRV64WitnessGuard, 1)
  /-- The constant for the length of a vector. -/
  third : StaticWord p H S base thirdAt 8 third
  /-- The constant for the distance between two headers. -/
  span : StaticWord p H S base spanAt 8 spanThird
  /-- The largest number of elements of the script stack. -/
  most : StaticWord p H S base mostAt 8 most

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {R : VerifyCall}

/-- The frame is on the shared stack. -/
theorem VerifyFixed.slot (fixed : VerifyFixed p H lib S base start R) (o : Word) (n : Nat)
    (fit : (o + 68496#64).toNat + n ≤ 69216) : Part (R.sp + o, n) S :=
  (R.slot o n fit).trans fixed.frame.inside

/-- The status word can be written. -/
theorem VerifyFixed.errWrite (fixed : VerifyFixed p H lib S base start R) :
    DataAccess p.writable R.err 4 :=
  ⟨fixed.errEven, span_part fixed.ses.write fixed.errInside fixed.ses.gap⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
