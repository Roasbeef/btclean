import BtcLean.Impl.ISA.Cells
import BtcLean.Impl.ISA.RangeOffsets

/-!
  # The data of one VerifyScript call on x86-64

  A call names its frame, its two scripts and its other arguments. The body
  has the stack pointer `sp`. The caller's stack pointer after the return is
  `sp + 768`.

  Checked claims:
  * The frame and the status word are all of the caller's memory that the
    function may change.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The arguments and the frame of one call. -/
structure VerifyCall where
  /-- The stack pointer of the body. -/
  sp : Word
  /-- The caller's registers. -/
  g : Nat → Word
  /-- The return address. -/
  back : Word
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
def range (R : VerifyCall) : Word × Nat := (R.sp - BitVec.ofNat 64 68560, 68560 + 768)

/-- All of its caller's memory that the function may change. -/
def ranges (R : VerifyCall) : List (Word × Nat) := [R.range, (R.err, 4)]

/-- The variables that the return needs. -/
def exits (R : VerifyCall) : List (Word × Nat × Word) :=
  [(696#64, 8, R.guard), (712#64, 8, R.g 3), (720#64, 8, R.g 12), (728#64, 8, R.g 13),
    (736#64, 8, R.g 14), (744#64, 8, R.g 15), (752#64, 8, R.g 5), (760#64, 8, R.back)]

/-- The variables that stay the same up to the release of the stacks. -/
def cells (R : VerifyCall) : List (Word × Nat × Word) :=
  R.exits ++ [(48#64, 8, R.sp + 112#64), (64#64, 8, R.checker), (72#64, 8, R.sig),
    (80#64, 8, R.witness), (88#64, 4, R.flags)]

/-- Every slot of the frame is in the range of the function. -/
theorem slot (R : VerifyCall) (o : Word) (n : Nat)
    (fit : (o + 68560#64).toNat + n ≤ 69328) : Part (R.sp + o, n) R.range := by
  have := Part.at_ (s := R.range) (o + 68560#64) n fit
  rwa [show R.range.1 + (o + 68560#64) = R.sp + o by
    change R.sp - 68560#64 + (o + 68560#64) = R.sp + o
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

/-- So is every list of slots. -/
theorem slots (R : VerifyCall) {os : List (Word × Nat)}
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328) :
    ∀ q ∈ StackBlock.spots R.sp os, Part q R.range := by
  intro q mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact R.slot o.1 o.2 (fit o own)

end VerifyCall

/-- A copy of the low half of a register keeps the low byte. -/
theorem lowByte_move (w : Word) : ((w.truncate 32).zeroExtend 64).truncate 8 = w.truncate 8 := by
  bv_decide

/-- Equal registers have equal low bytes. -/
theorem lowByte_eq {a b : Word} {x : BitVec 8} (same : a = b) (low : b.truncate 8 = x) :
    a.truncate 8 = x := same ▸ low

end BtcLean.Impl.ISA.X86.ScriptHash
