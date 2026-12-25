import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.X86.PayToHashItem

/-!
  # The parts of DropN on x86-64

  Checked claims:
  * One pass of the loop asks NipN for the removal of the top item.
  * The loop ends when its counter is zero, and the routine returns nil.
  * For the count zero the routine asks for a script error and returns it.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Drop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64DropNBase

/-- The frame of the routine and its argument slots. -/
abbrev layout : Layout := ⟨56, 16⟩

/-- The words of the frame: the stack and the return address. -/
abbrev saved (stk link : Word) : Fields := [(64, 8, stk), (56, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link stk : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The counter in the low half of a register. -/
abbrev half (n : Nat) : Word := (BitVec.ofNat 32 n).zeroExtend 64

/-- A small counter fits in 32 bits. -/
theorem narrow (small : n < 2 ^ 31) : word n = half n := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A small positive counter is positive as a signed number. -/
theorem positive (small : n + 1 < 2 ^ 31) :
    ¬decide ((BitVec.ofNat 32 (n + 1)).toInt ≤ 0) = true := by
  have value : (BitVec.ofNat 32 (n + 1)).toNat = n + 1 := by
    rw [BitVec.toNat_ofNat]
    omega
  rw [decide_eq_true_eq, BitVec.toInt_eq_toNat_of_lt (by omega), value]
  omega

/-- The counter goes down by one. -/
theorem down (n : Nat) : BitVec.truncate 32 (half (n + 1) - 1) = BitVec.ofNat 32 n := by
  have : BitVec.ofNat 32 (n + 1) = BitVec.ofNat 32 n + 1 := by
    rw [BitVec.ofNat_add]
    rfl
  rw [half, this]
  generalize BitVec.ofNat 32 n = v
  bv_decide

/-- A positive count leads to the loop. -/
theorem enter (h : Kept p H layout sp g depth I start first [(56, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p)
    (run : Runs here (sp + word 56) g s) (r0 : s.regs 0 = stk)
    (r3 : s.regs 3 = word (n + 1)) (small : n + 1 < 2 ^ 31) :
    CheckedArrives p s fun u => Runs (here + 103) sp g u ∧ u.regs 0 = stk ∧
      u.regs 3 = half (n + 1) ∧
      Kept p H layout sp g depth I start first (saved stk link) 0 u.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 56 48 [(56, 8, link)]
  rw [r3, narrow small, low_half, ite_eq_right (positive small)]
  go_step text 103 run [r0, r3]
  go_put user code k text 64 8 (stk) rfl
  go_step text 103 run [r0, r3]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, run.thread, run.low,
    run.high⟩, r0, r3.trans (narrow small), k⟩

/-- A pass of the loop asks for the removal of the top item. -/
theorem pass (h : Kept p H layout sp g depth I start first (saved stk link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 103) sp g s) (r0 : s.regs 0 = stk) (r3 : s.regs 3 = half (n + 1))
    (small : n + 1 < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first ((20, 4, half (n + 1)) :: saved stk link) cost m ∧
      Enters btcdAMD64NipNBase (here + 119) sp g m u ∧ u.regs 0 = stk ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r3, low_half]
  rw [ite_eq_right (positive small)]
  go_step text run [r3]
  go_half user code k text 20 (BitVec.ofNat 32 (n + 1))
  go_step text run [r3, r0]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, r0, rfl⟩

/-- After the removal the counter goes down. -/
theorem again (h : Kept p H layout sp g depth I start first
      ((20, 4, half (n + 1)) :: saved stk link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p)
    (run : Runs (here + 119) sp g s) (r7 : s.regs 7 = 0) :
    CheckedArrives p s fun u => Runs (here + 103) sp g u ∧ u.regs 0 = stk ∧
      u.regs 3 = half n ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 103 run [r7]
  rw [ite_eq_left (by decide)]
  go_step text 103 run [known% k 20 4 (half (n + 1)), known% k 64 8 (stk),
    low_half, down]
  exact ⟨k.get user 20 4 (by decide), k.get user 64 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl⟩

/-- With the counter zero the routine returns nil. -/
theorem finish (h : Kept p H layout sp g depth I start first (saved stk link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 103) sp g s) (r3 : s.regs 3 = half 0) :
    CheckedArrives p s fun u => Runs link (sp + word 64) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 56#64) 8 = link := k.holds (56, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [r3]
  rw [ite_eq_left (by decide)]
  go_step text run [back]
  exact ⟨k.get user 48 8 (by decide), k.get user 56 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- For the count zero the routine asks for a script error. -/
theorem refuse (h : Kept p H layout sp g depth I start first [(56, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 56) g s) (r3 : s.regs 3 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first
        [(40, 8, 46), (32, 8, here + 3389967#64), (24, 8, 28), (56, 8, link)] 0 m ∧
      Enters btcdAMD64ConvTBase (here + 76) sp g m u ∧
      u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧ u.regs 3 = sp + word 24 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 56 48 [(56, 8, link)]
  rw [r3, ite_eq_left (by decide)]
  go_step text run []
  go_put user code k text 24 8 (28) rfl
  go_step text run []
  go_put user code k text 32 8 (here + 3389967#64) rfl
  go_step text run []
  go_put user code k text 40 8 (46) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2780000#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The routine returns the error. -/
theorem fail (h : Kept p H layout sp g depth I start first l cost s.mem) (known : (56, 8, link) ∈ l)
    (code : Linked p I start (here, btcdAMD64DropN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 76) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 64) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 56#64) 8 = link := k.holds (56, 8, link) known
  refine from_pc run.pc ?_
  go_step text run [back]
  exact ⟨k.get user 48 8 (by decide), k.get user 56 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.PayToHash.Drop
