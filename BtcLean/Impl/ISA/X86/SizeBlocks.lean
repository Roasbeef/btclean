import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.NipBlocks
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The blocks of OP_SIZE on x86-64

  The function reads the length of the top item and pushes it with PushInt. The
  compiler put the code of the read and of the error into the function.
-/

namespace BtcLean.Impl.ISA.X86.Size

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64OpSizeBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨48, 40⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link : Word}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)}
  {xs : List Item} {x : Item} {s : State}

/-- The function calls PushInt with the length of the top item. -/
theorem measures
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(48, 8, link)]
      cost (x :: xs) s.mem)
    (code : Linked p I start (here, btcdAMD64OpSize)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 48) g s) (at_ : s.regs 6 = vm) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(48, 8, link)] 0 m ∧
      Enters btcdAMD64PushIntBase (here + 165) sp g m u ∧ u.regs 0 = vm + 288 ∧
        u.regs 3 = word x.bytes.length := by
  subst at_
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have fit := b.owned.small
  have few := b.holds.room
  go_open user code h text run 48 40 [(48, 8, link)]
  replace b := b.turn h
  have count := b.holds.count
  have ⟨_, load8, load0⟩ := b.loads user
  have e8 : s.regs 6 + 288 + 8 = s.regs 6 + 296 := by bv_decide
  rw [e8] at load8 count
  rw [List.length_cons] at few count
  have ⟨_, own, order, item⟩ := b.above (hi := [])
  have low : (word (xs.length + 1)).truncate 32 = BitVec.ofNat 32 (xs.length + 1) := by
    simp [word]
  rw [List.nil_append, List.length_cons] at order
  refine ⟨load8, ?_⟩
  rw [count, low, count_int (by omega), ite_eq_right (by simp)]
  go_step text run [own]
  rw [order, ite_eq_right (by decide)]
  go_step text run [b.holds.table, Nip.triple, Nip.octuple, (Nip.below_slot main _).2.1]
  have inside := (b.owned.slot (d := xs.length) (by omega)).read
  refine ⟨load0, user.read (inside.field 8 8 (by decide)), ?_⟩
  go_step text run [item.2.1]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, item.2.1⟩

/-- The stack is empty, so the function builds the error in its frame and
converts it. -/
theorem complains
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots [(48, 8, link)]
      cost [] s.mem)
    (code : Linked p I start (here, btcdAMD64OpSize)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 48) g s) (at_ : s.regs 6 = vm) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(32, 8, word 31), (24, 8, ptr), (16, 8, word 28), (48, 8, link)] 0 m ∧
      Enters btcdAMD64ConvTBase (here + 118) sp g m u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
      u.regs 3 = sp + word 16 := by
  subst at_
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 48 40 [(48, 8, link)]
  replace b := b.turn h
  have count := b.holds.count
  have ⟨_, load8, _⟩ := b.loads user
  have e8 : s.regs 6 + 288 + 8 = s.regs 6 + 296 := by bv_decide
  rw [e8] at load8 count
  refine ⟨load8, ?_⟩
  rw [count, ite_eq_left (by decide)]
  go_step text run []
  go_put user code h text 88 8 (s.regs 6) rfl
  replace h := h.forget (l' := [(48, 8, link)]) (by simp)
  go_step text run []
  go_put user code h text 16 8 (word 28) rfl
  go_step text run []
  go_put user code h text 24 8 _ rfl
  go_step text run []
  go_put user code h text 32 8 (word 31) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2828128#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The function returns the converted error. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpSize)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 118) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 0 = btcdAMD64ErrorITabBase := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 48 8 link
  have table : here + (3592064 : Word) = btcdAMD64ErrorITabBase := by decide
  refine from_pc run.pc ?_
  go_step text run []
  refine ⟨k.get user 88 8 (by decide), ?_⟩
  go_step text run [table, ret, BitVec.add_assoc]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide),
    by rwa [show readLE s.mem (sp + 48#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The function returns nil after PushInt. -/
theorem ends (b : Stage p H layout rs sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpSize)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 165) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧ u.regs 0 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 48 8 link
  refine from_pc run.pc ?_
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide),
    by rwa [show readLE s.mem (sp + 48#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.Size
