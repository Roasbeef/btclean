import BtcLean.Impl.ISA.RV64.ExecuteFindReserve

/-!
  # The checked RV64 opcode boundary reader

  Checked claims:
  * Each call checks its actual goroutine guard and saves both
    the caller link and the current script pointer.
  * The end cursor returns minus one without a script byte load.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

/-- The reader saves the link at its stack pointer and the script
pointer at the first incoming argument slot. -/
def opEndSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) (r 1)) (sp + 16) (r 10)

/-- Both actual stores precede the end-of-script test. -/
theorem opEndStart (mapped : Mapped btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd m)
    (ex : TextAccess p btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size)
    (safe : DisjointRead sp 24 btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size)
    (write : Span p.writable sp 24) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 8) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64ScriptOpEndBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ScriptOpEndBase + 42 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 13 = r 13 ∧
      t.mem = opEndSaved m sp r) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64]
  apply frameStore saved safe write aligned (by decide) (by decide)
  intro fresh
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl⟩

/-- Offset 25 is already the end of a 25-byte script. The helper
returns minus one without a script read. -/
theorem opEndStop (mapped : Mapped btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd m)
    (ex : TextAccess p btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size)
    (read : DataAccess p.readable sp 8) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64FindAndDeleteBase + 324)
    (len : r 11 = 25) (atEnd : r 13 = 25) :
    RunToRet (some p) ⟨btcdRV64ScriptOpEndBase + 42, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + 324 ∧ t.mem = m ∧ t.regs 2 = sp + 8 ∧
      t.regs 27 = r 27 ∧ t.regs 10 = -1) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64ScriptOpEndBase
      btcdRV64ScriptOpEnd.size) := Need.some.mpr ex
  rv_block mapped
  rw [len, atEnd, ite_eq_left (by decide)]
  rv_block mapped
  rw [stack, saved]
  refine ⟨read, by decide, ?_⟩
  simp

end BtcLean.Impl.ISA.RV64.Execute
