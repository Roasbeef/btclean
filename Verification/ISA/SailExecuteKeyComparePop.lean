import SailExecuteKeyCompareAccess

/-!
  # A paired 20-byte operand pop

  Both operand pops use the same nipN call with a different return
  address and depth. Prove its stack and heap ranges against the
  ordinary RAM permissions.

  Checked claims:
  * Each checked pop and paired return use the same original slot
    and the same resulting state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open PushFixture (ram below)
open EngineWitness (separate)
open NewEngine (SliceAt)
open Execute (base)
open EngineWitness.KeyHash (equalSP nipSP OperandPop)

set_option maxRecDepth 65536

variable {s : State}

/-- A bounded pop through nipN returns the top 20-byte operand and
its measured capacity at the recorded equality caller. -/
theorem comparePop {link data cap : Word} {d : Nat}
    (small : d < 4) (even : link &&& ~~~1 = link)
    (loaded : Loaded ram CompareImages s.mem)
    (pc : s.pc = btcdRV64NipNBase) (ra : s.regs 1 = link)
    (top : s.regs 2 = equalSP) (thread : s.regs 27 = 0x6000)
    (ptr : s.regs 10 = EngineWitness.window 0 + 288) (zero : s.regs 11 = 0)
    (guard : readLE s.mem (0x6000 + 16) 8 = 0x7000)
    (base : readLE s.mem (EngineWitness.window 0 + 288) 8 = EngineWitness.window 2)
    (depth : readLE s.mem (EngineWitness.window 0 + 288 + 8) 8 = word (d + 1))
    (item : SliceAt s.mem (StackPush.slot (EngineWitness.window 2) d) data 20 cap) :
    ∃ t, OperandPop link data cap d s t ∧ CheckedTrace comparePolicy s t ∧
      PairedReturnIn ram CompareImages s (· = t) := by
  obtain ⟨ex, image, _⟩ := loaded _ _ .pop
  have update : DataAccess ram.writable (EngineWitness.window 0 + 288 + 8) 8 :=
    ⟨by decide, heapWrite (by decide) (by decide)⟩
  have ok : Span ram.readable (StackPush.slot (EngineWitness.window 2) d) 24 ∧
      (StackPush.slot (EngineWitness.window 2) d).toNat % 8 = 0 ∧
      DisjointRead nipSP 136 (StackPush.slot (EngineWitness.window 2) d) 24 := by
    have choices : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases choices with rfl | rfl | rfl | rfl <;>
      exact ⟨heapRead (by decide) (by decide), by decide,
        separate (by decide) (by decide) (by decide)⟩
  obtain ⟨before, t, path, decoded, step, resume, stack, g, mem, result⟩ :=
    Execute.nipTop (p := comparePolicy) (sp := nipSP) (r := s.regs) (d := d)
      (by omega) image (member_access .pop ex)
      (separate (by decide) (by decide) (by decide))
      (EngineWitness.writable (by decide) (by decide)) (by decide)
      ⟨by decide, below (by decide)⟩
      (by rw [top]; decide) (by rw [thread]; exact ⟨by decide, below (by decide)⟩)
      (by rw [thread, guard]; decide)
      (heapRead (by decide) (by decide)) (by decide) update ok.1 ok.2.1
      (separate (by decide) (by decide) (by decide)) ok.2.2 ptr zero
      (by rw [ra]; exact even) base depth item
  rw [← pc] at path
  rw [ra] at mem
  have pair := compareReturn (t := t) loaded ⟨before, t, path, decoded, step, rfl⟩
  exact ⟨t, ⟨pc, ra, ptr, zero, pair.1, resume.trans ra, stack.trans top,
    g.trans thread, mem, result⟩, path.tail step, pair.2⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.comparePop

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
