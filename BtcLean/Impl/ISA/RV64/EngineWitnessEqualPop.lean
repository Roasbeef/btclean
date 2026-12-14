import BtcLean.Impl.ISA.RV64.EngineWitnessEqualStack

/-!
  # Removing a live operand from btcd's main stack

  Checked claims:
  * A top slice in one of the four occupied slots returns its
    pointer, length, capacity and nil error through the linked
    nipN return.
  * The only changes are the saved link and depth decrement.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


variable {link data cap : Word} {d : Nat}

/-- The checked call uses index zero and returns the original top header. -/
def OperandPop (link data cap : Word) (d : Nat) (s t : State) : Prop :=
  s.pc = btcdRV64NipNBase ∧ s.regs 1 = link ∧ s.regs 10 = window 0 + 288 ∧
  s.regs 11 = 0 ∧ Returns permissions s (· = t) ∧
  t.pc = link ∧ t.regs 2 = equalSP ∧ t.regs 27 = 0x6000 ∧
  t.mem = nippedAt s.mem nipSP (window 0 + 288) link d ∧
  t.regs 10 = data ∧ t.regs 11 = 20 ∧ t.regs 12 = cap ∧ t.regs 13 = 0 ∧ t.regs 14 = 0

/-- The linked pop includes a checked return instruction. -/
theorem OperandPop.trace (pop : OperandPop link data cap d s t) :
    CheckedTrace permissions s t := by
  obtain ⟨_, _, _, _, ⟨_, _, path, _, step, rfl⟩, _⟩ := pop
  exact path.tail step

/-- The reached stack supplies the four readable header ranges and
the receiver allows the checked depth decrement. -/
theorem operandPop (small : d < 4) (even : link &&& ~~~1 = link)
    (image : Text.Mapped btcdRV64NipNBase btcdRV64NipN s.mem)
    (ex : TextAccess permissions btcdRV64NipNBase btcdRV64NipN.size)
    (pc : s.pc = btcdRV64NipNBase) (ra : s.regs 1 = link)
    (top : s.regs 2 = equalSP) (thread : s.regs 27 = 0x6000)
    (ptr : s.regs 10 = window 0 + 288) (zero : s.regs 11 = 0)
    (guard : readLE s.mem (0x6000 + 16) 8 = 0x7000)
    (base : readLE s.mem (window 0 + 288) 8 = window 2)
    (depth : readLE s.mem (window 0 + 288 + 8) 8 = word (d + 1))
    (item : SliceAt s.mem (StackPush.slot (window 2) d) data 20 cap) :
    ∃ t, OperandPop link data cap d s t := by
  have update : DataAccess permissions.writable (window 0 + 288 + 8) 8 := by
    refine ⟨by decide, interval (by decide) ?_⟩
    intro a start stop
    exact .inr ⟨(show 0x4000000 ≤ (window 0 + 288 + 8).toNat by decide).trans start,
      stop.trans_le (by decide)⟩
  have ok : Span permissions.readable (StackPush.slot (window 2) d) 24 ∧
      (StackPush.slot (window 2) d).toNat % 8 = 0 ∧
      DisjointRead nipSP 136 (StackPush.slot (window 2) d) 24 := by
    have choices : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases choices with rfl | rfl | rfl | rfl <;>
      exact ⟨readable (by decide), by decide, separate (by decide) (by decide) (by decide)⟩
  obtain ⟨before, t, path, decoded, step, resume, stack, g, mem, result⟩ :=
    nipTop (sp := nipSP) (r := s.regs) (d := d) (by omega) image ex
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) ⟨by decide, readable (by decide)⟩
      (by rw [top]; decide) (by rw [thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [thread, guard]; decide)
      (readable (by decide)) (by decide) update ok.1 ok.2.1
      (separate (by decide) (by decide) (by decide)) ok.2.2 ptr zero
      (by rw [ra]; exact even) base depth item
  rw [← pc] at path
  rw [ra] at mem
  exact ⟨t, pc, ra, ptr, zero, ⟨before, t, path, decoded, step, rfl⟩,
    resume.trans ra, stack.trans top, g.trans thread, mem, result⟩


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
