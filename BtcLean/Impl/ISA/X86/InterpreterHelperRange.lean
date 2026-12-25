import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterMultiCounts
import BtcLean.Impl.ISA.X86.InterpreterPopCode

/-!
  # The check of a stack index on x86-64

  `std::vector::_M_range_check` compares an index with the number of
  elements. It throws an exception for a bad index. The handlers call it
  only with good ones.

  Checked claims:
  * With an index below the number of elements the function returns, and it
    changes only one slot below the stack pointer of the caller.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp out back guard : Word} {r : Nat → Word} {f : Flags}
  {i count : Nat}

/-- The slot of the stack guard. -/
def rangeSlots : List (Word × Nat) := [(18446744073709551592#64, 8)]

/-- A good index passes. -/
theorem rangeBody (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551608#64) (user : back.toNat < 2 ^ 47)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (first : r 7 = out) (last : r 6 = out + word (24 * count)) (index : r 2 = word i)
    (lt : i < count) (small : count < 2 ^ 20) :
    CheckedArrives p ⟨coreAMD64StackRangeBase, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.fsBase = fs ∧
      Changes (spots sp rangeSlots) m t.mem) := by
  have linked := (helpers .range).1
  have ex := (helpers .range).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreAMD64StackRangeBase = coreAMD64StackRangeBase + 0 by decide]
  have count_ : 12297829382473034411#64 * (word (24 * count)).sshiftRight 3 = word count :=
    (BitVec.mul_comm _ _).trans (Multi.quotient (by omega))
  have less : decide ((word i).toNat < (word count).toNat) = true := by
    rw [Counts.value (by omega), Counts.value (by omega)]
    exact decide_eq_true lt
  x86_steps 4 linked ex room [top, first, last, index, guardAt, link,
    Counts.distance, count_, less,
    StackReads.foreign awayGuard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.sub_self,
    beq_self_eq_true]
  have c24 : (18446744073709551584#64 + 24 : Word) = 18446744073709551608#64 := by decide
  have c32 : (18446744073709551584#64 + (24 + 8) : Word) = 0#64 := by decide
  simp only [c24, c32, BitVec.add_zero]
  refine ⟨?_, ?_, trivial, ?_, by spot_changes⟩
  · x86_norm [link]
    exact user
  · x86_norm [link]
  · simp [calleeSaved]

end BtcLean.Impl.ISA.X86.Interpreter
