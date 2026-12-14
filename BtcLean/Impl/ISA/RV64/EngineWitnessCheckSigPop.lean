import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigStack

/-!
  # A nonempty CHECKSIG operand on RV64

  Checked claims:
  * Either of the two stack depths admits the linked index-zero pop.
  * The call returns all three words of the selected slice and decrements depth.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

variable {link data len cap : Word} {d : Nat}

/-- The checked call uses index zero and returns the original top header. -/
def CheckSigPop (link data len cap : Word) (d : Nat) (s t : State) : Prop :=
  s.pc = btcdRV64NipNBase ∧ s.regs 1 = link ∧ s.regs 10 = window 0 + 288 ∧
  s.regs 11 = 0 ∧ Returns permissions s (· = t) ∧
  t.pc = link ∧ t.regs 2 = checkSigSP ∧ t.regs 27 = 0x6000 ∧
  t.mem = nippedAt s.mem checkSigPopSP (window 0 + 288) link d ∧
  t.regs 10 = data ∧ t.regs 11 = len ∧ t.regs 12 = cap ∧ t.regs 13 = 0 ∧ t.regs 14 = 0

/-- The linked pop includes a checked return instruction. -/
theorem CheckSigPop.trace (pop : CheckSigPop link data len cap d s t) :
    CheckedTrace permissions s t := by
  obtain ⟨_, _, _, _, ⟨_, _, path, _, step, rfl⟩, _⟩ := pop
  exact path.tail step

/-- The reached stack supplies the four readable header ranges and
the receiver allows the checked depth decrement. -/
theorem checkSigPop (small : d < 2) (even : link &&& ~~~1 = link)
    (image : Text.Mapped btcdRV64NipNBase btcdRV64NipN s.mem)
    (ex : TextAccess permissions btcdRV64NipNBase btcdRV64NipN.size)
    (pc : s.pc = btcdRV64NipNBase) (ra : s.regs 1 = link)
    (top : s.regs 2 = checkSigSP) (thread : s.regs 27 = 0x6000)
    (ptr : s.regs 10 = window 0 + 288) (zero : s.regs 11 = 0)
    (guard : readLE s.mem (0x6000 + 16) 8 = 0x7000)
    (base : readLE s.mem (window 0 + 288) 8 = window 2)
    (depth : readLE s.mem (window 0 + 288 + 8) 8 = word (d + 1))
    (item : SliceAt s.mem (StackPush.slot (window 2) d) data len cap) :
    ∃ t, CheckSigPop link data len cap d s t := by
  have update : DataAccess permissions.writable (window 0 + 288 + 8) 8 := by
    refine ⟨by decide, interval (by decide) ?_⟩
    intro a start stop
    exact .inr ⟨(show 0x4000000 ≤ (window 0 + 288 + 8).toNat by decide).trans start,
      stop.trans_le (by decide)⟩
  have ok : Span permissions.readable (StackPush.slot (window 2) d) 24 ∧
      (StackPush.slot (window 2) d).toNat % 8 = 0 ∧
      DisjointRead checkSigPopSP 136 (StackPush.slot (window 2) d) 24 := by
    have choices : d = 0 ∨ d = 1 := by omega
    rcases choices with rfl | rfl <;>
      exact ⟨readable (by decide), by decide, separate (by decide) (by decide) (by decide)⟩
  obtain ⟨before, t, path, decoded, step, resume, stack, g, mem, result⟩ :=
    nipTop (sp := checkSigPopSP) (r := s.regs) (d := d) (by omega) image ex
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
