import BtcLean.Impl.ISA.Cells
import BtcLean.Impl.ISA.RV64.CoreRoom
import BtcLean.Impl.ISA.RangeOffsets

/-!
  # The parameters of one VerifyScript call on RV64

  Offsets are relative to the stack pointer of the body. The script stack
  has its header at 56 and its copy at 80. The execution data of the three
  EvalScript calls is at 216, 344 and 472.

  Checked claims:
  * Every slot of the frame is in the range that the function may change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The arguments and the frame of one call. -/
structure VerifyCall where
  /-- The stack pointer of the body. -/
  sp : Word
  /-- The caller's registers. -/
  g : Nat → Word
  /-- The return address. -/
  back : Word
  /-- The address of the stack guard. -/
  cell : Word
  /-- The stack guard. -/
  guard : Word
  /-- The object of the unlocking script. -/
  sig : Word
  /-- Its bytes. -/
  sigData : Word
  /-- Its contents. -/
  sigCode : List UInt8
  /-- The object of the locking script. -/
  lock : Word
  /-- Its bytes. -/
  lockData : Word
  /-- Its contents. -/
  lockCode : List UInt8
  /-- The vector of the witness items. -/
  witness : Word
  /-- The witness items. -/
  items : List (List UInt8)
  /-- The verification flags. -/
  flags : Word
  /-- The signature checker. -/
  checker : Word
  /-- The status word. -/
  err : Word

namespace VerifyCall

/-- The frame of the function with the stack below it. -/
def range (R : VerifyCall) : Word × Nat := (R.sp - BitVec.ofNat 64 68496, 68496 + 720)

/-- All of its caller's memory that the function may change. -/
def ranges (R : VerifyCall) : List (Word × Nat) := [R.range, (R.err, 4)]

/-- The variables that the return needs. They stay the same during the
whole call. -/
def cells (R : VerifyCall) : List (Word × Nat × Word) :=
  [(600#64, 8, R.guard), (616#64, 8, R.g 27), (624#64, 8, R.g 26), (632#64, 8, R.g 25),
    (640#64, 8, R.g 24), (648#64, 8, R.g 23), (656#64, 8, R.g 22), (664#64, 8, R.g 21),
    (672#64, 8, R.g 20), (680#64, 8, R.g 19), (688#64, 8, R.g 18), (696#64, 8, R.g 9),
    (704#64, 8, R.g 8), (712#64, 8, R.back)]

/-- The registers that hold their values from the prologue to the epilogue. -/
def live (R : VerifyCall) : List (Nat × Word) :=
  [(2, R.sp), (3, R.g 3), (4, R.g 4), (24, R.cell)]

/-- The registers that hold the arguments up to the release of the stacks. -/
def held (R : VerifyCall) : List (Nat × Word) :=
  R.live ++ [(8, R.err), (18, R.witness), (19, R.sig), (20, R.checker)]

/-- The registers of the prologue. -/
def early (R : VerifyCall) : List (Nat × Word) := R.held ++ [(9, R.flags), (23, R.lock)]

/-- The registers from the first script to the redeem script. -/
def main (R : VerifyCall) : List (Nat × Word) := R.early ++ [(26, R.sp + 56#64)]

/-- Every slot of the frame is in the range of the function. -/
theorem slot (R : VerifyCall) (o : Word) (n : Nat)
    (fit : (o + 68496#64).toNat + n ≤ 69216) : Part (R.sp + o, n) R.range := by
  have := Part.at_ (s := R.range) (o + 68496#64) n fit
  rwa [show R.range.1 + (o + 68496#64) = R.sp + o by
    change R.sp - 68496#64 + (o + 68496#64) = R.sp + o
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

/-- So is every list of slots. -/
theorem slots (R : VerifyCall) {os : List (Word × Nat)}
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
    ∀ q ∈ StackBlock.spots R.sp os, Part q R.range := by
  intro q mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact R.slot o.1 o.2 (fit o own)

end VerifyCall

end BtcLean.Impl.ISA.RV64.CoreScriptHash
