import BtcLean.Impl.ISA.LoopPick
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The blocks of OP_ROLL on x86-64

  The function pops the index with PopInt, limits it to 32 bits and calls RollN.
-/

namespace BtcLean.Impl.ISA.X86.RollIndex

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64OpRollBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨32, 40⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm link : Word} {n : Int}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)} {s : State}

/-- The function opens its frame and calls PopInt. -/
theorem asks (b : Stage p H layout rs sp g depth I start first [(32, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpRoll)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 32) g s) (at_ : s.regs 6 = vm) (read : Span p.readable vm 1) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(16, 8, vm + 288), (32, 8, link)] 0 m ∧
      Enters btcdAMD64StackPopIntBase (here + 37) sp g m u ∧ u.regs 0 = vm + 288 := by
  subst at_
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 32 24 [(32, 8, link)]
  refine ⟨user.read read, ?_⟩
  go_put user code h text 16 8 (s.regs 6 + 288) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The function passes a small index on to RollN. -/
theorem passes
    (b : Stage p H layout rs sp g depth I start first [(16, 8, vm + 288), (32, 8, link)] cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64OpRoll)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 37) sp g s)
    (value : s.regs 0 = BitVec.ofInt 64 n) (nil : s.regs 3 = 0) (small : n.natAbs < 2 ^ 31) :
    CheckedArrives p s fun u => Enters btcdAMD64RollNBase (here + 89) sp g s.mem u ∧
      u.regs 0 = vm + 288 ∧ ((u.regs 3).truncate 32).toInt = n := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w16 := known% h 16 8 (vm + 288)
  refine from_pc run.pc ?_
  go_step text run [nil]
  rw [ite_eq_right (by decide)]
  go_step text run [value]
  have same : (BitVec.ofInt 64 n).toInt = n := BitVec.toInt_ofInt_eq_self (by decide)
    (by omega) (by omega)
  rw [ite_eq_left (decide_eq_true (by
    rw [same]
    refine (show n ≤ 2147483647 by omega).trans_eq ?_
    decide))]
  go_step text run []
  rw [ite_eq_left (decide_eq_true (by
    rw [value, same]
    refine Eq.trans_le ?_ (show -2147483648 ≤ n by omega)
    decide))]
  go_step text run [w16]
  refine ⟨h.get user 16 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, ?_⟩
  have low (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by simp
  change (((s.regs 0).truncate 32).zeroExtend 64 |>.truncate 32).toInt = n
  rw [low]
  exact (congrArg (fun w : Word => (w.truncate 32).toInt) value).trans (Loop.low_index small)

/-- The function returns the error of PopInt. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(32, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpRoll)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 37) sp g s) (bad : s.regs 3 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 40) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 3 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 32 8 link
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 24 8 (by decide), k.get user 32 8 (by decide),
    by rwa [show readLE s.mem (sp + 32#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The function returns the result of RollN. -/
theorem ends (b : Stage p H layout rs sp g depth I start first [(32, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpRoll)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 89) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 40) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 32 8 link
  refine from_pc run.pc ?_
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 24 8 (by decide), k.get user 32 8 (by decide),
    by rwa [show readLE s.mem (sp + 32#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.RollIndex
