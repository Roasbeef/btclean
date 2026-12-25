import BtcLean.Impl.ISA.X86.PayToHashEqual
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The last blocks of OP_EQUAL on x86-64

  `PayToHashEqual` has the blocks up to the answer of the comparison. The blocks
  here return the error of a pop, and they push the answer on any stack.
-/

namespace BtcLean.Impl.ISA.X86.EqualOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash.Equal (here layout saved)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link ptr : Word}
  {depth slots cost len : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)}
  {xs : List Item} {x : Item} {s : State}

/-- The function returns the error of the first pop. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(112, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 47) sp g s) (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 7 ∧ u.regs 3 = s.regs 6 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 112 8 link
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 104 8 (by decide), k.get user 112 8 (by decide),
    by rwa [show readLE s.mem (sp + 112#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The function returns the error of the second pop. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(112, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 79) sp g s) (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 7 ∧ u.regs 3 = s.regs 6 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 112 8 link
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 104 8 (by decide), k.get user 112 8 (by decide),
    by rwa [show readLE s.mem (sp + 112#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The function pushes the answer and returns nil. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots
      (saved ptr vm link len) cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual)) (user : Canonical p)
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 153) sp g s)
    (at_ : s.regs 1 = x.ptr) (size : s.regs 0 = word x.bytes.length)
    (room : s.regs 0 = word x.cap) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots
        (saved ptr vm link len) cost (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w152 := known% h 152 8 vm
  have ⟨load16, load8, load0⟩ := b.loads user
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : vm + 288 + 8 = vm + 296 := by bv_decide
  have e16 : vm + 288 + 16 = vm + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  go_step text run [w152, limit, count, b.holds.table, next_count]
  refine ⟨h.get user 152 8 (by decide), load16, load8, load0, ?_⟩
  go_append user code quiet text run b free here 8672912 x at_ size room
  have k := b.stage.kept
  have ret := known% k 112 8 link
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 104 8 (by decide), k.get user 112 8 (by decide),
    by rwa [show readLE _ (sp + 112#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b⟩

end BtcLean.Impl.ISA.X86.EqualOp
