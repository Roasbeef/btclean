import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The blocks of btcd's Tuck on x86-64

  Tuck pops two items. Then it pushes the first one, the second one and the
  first one again. The compiler put the code of the three pushes into the
  method.
-/

namespace BtcLean.Impl.ISA.X86.Tuck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64TuckBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨120, 8⟩

/-- The words that the method saves after the first pop. -/
def saved (link stk : Word) (x : Item) : Segwit.Fields :=
  [(104, 8, x.ptr), (72, 8, word x.bytes.length), (88, 8, word x.cap), (128, 8, stk),
    (120, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d cost k : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x y : Item} {rs : List (Word × Nat)} {s : State}

/-- The method opens its frame and asks nipN for the top item. -/
theorem opens
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(120, 8, link)] cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64Tuck)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 120) g s) (at_ : s.regs 0 = stk) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots
        [(128, 8, stk), (120, 8, link)] cost xs m ∧
      Enters btcdAMD64NipNBase (here + 37) sp g m u ∧ u.regs 0 = stk ∧
      ((u.regs 3).truncate 32).toInt = 0 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 120 112 [(120, 8, link)]
  rw [at_]
  go_put user code h text 128 8 stk rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, b.turn h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, at_, rfl⟩

/-- The method saves the first item and asks nipN for the next one. -/
theorem again
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(128, 8, stk), (120, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64Tuck)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 37) sp g s) (item : Nip.Popped x s.regs) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost xs
        m ∧
      Enters btcdAMD64NipNBase (here + 77) sp g m u ∧ u.regs 0 = stk ∧
      ((u.regs 3).truncate 32).toInt = 0 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  go_step text run []
  go_put user code h text 88 8 (word x.cap) item.room
  go_step text run []
  go_put user code h text 72 8 (word x.bytes.length) item.size
  go_step text run []
  go_put user code h text 104 8 x.ptr item.ptr
  have w128 := known% h 128 8 stk
  go_step text run [w128]
  refine ⟨h.get user 128 8 (by decide), ?_⟩
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, b.turn h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The registers after the first push hold both items. -/
structure Both (stk : Word) (x y : Item) (r : Nat → Word) : Prop where
  /-- The stack object. -/
  stack : r 2 = stk
  /-- The first item. -/
  first : r 13 = x.ptr ∧ r 9 = word x.bytes.length ∧ r 6 = word x.cap
  /-- The second item. -/
  second : r 0 = y.ptr ∧ r 3 = word y.bytes.length ∧ r 1 = word y.cap

/-- The method pushes the first item. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64Tuck)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 77) sp g s) (item : Nip.Popped y s.regs)
    (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs (here + 298) sp g u ∧ Both stk x y u.regs ∧
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
        (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  go_step text run []
  go_put user code h text 64 8 (word y.bytes.length) item.size
  go_step text run []
  go_put user code h text 80 8 (word y.cap) item.room
  go_step text run []
  go_put user code h text 96 8 y.ptr item.ptr
  go_forget h (saved link stk x)
  have w128 := known% h 128 8 stk
  have b := b.turn h
  go_step text run [w128, b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨h.get user 128 8 (by decide), load16, load8, load0, ?_⟩
  rw [ite_eq_left (fits_array free b.owned.small)]
  go_step text run []
  refine b.pushCount user code x rfl rfl fun _ w text => ?_
  have k := w.stage.kept
  have w72 := known% k 72 8 (word x.bytes.length)
  go_step text run [Nip.triple, Nip.octuple, Nip.below_slot, w72]
  refine ⟨k.get user 72 8 (by decide), ?_⟩
  refine b.pushSize w free user code rfl rfl fun _ w text => ?_
  have k := w.stage.kept
  have w88 := known% k 88 8 (word x.cap)
  go_step text run [Nip.triple, Nip.octuple, Nip.below_slot, w88]
  refine ⟨k.get user 88 8 (by decide), ?_⟩
  refine b.pushRoom w free user code rfl rfl fun _ w text => ?_
  have k := w.stage.kept
  have w104 := known% k 104 8 x.ptr
  have flag : here + 8625712#64 = btcdAMD64Barrier := by decide
  go_step text run []
  rw [flag, quiet.now k.frame, ite_eq_right (by decide)]
  refine ⟨user.read (by simpa using (quiet.1.mono fun _ r => r.1).field 0 4 (by decide)), ?_⟩
  go_step text run [w104]
  refine ⟨k.get user 104 8 (by decide), ?_⟩
  go_step text run [Nip.triple, Nip.octuple, Nip.below_slot]
  refine b.pushAddress w free user code rfl rfl fun _ b _ text => ?_
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, ⟨rfl, rfl, rfl⟩, item.ptr, item.size, item.room⟩, b⟩

/-- The method pushes the second item and the first one again. -/
theorem ends
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64Tuck)) (user : Canonical p)
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 298) sp g s)
    (r : Both stk x y s.regs) (free : xs.length + 1 < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
        (x :: y :: xs) u.mem := by
  obtain rfl := r.stack
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have free1 : xs.length < slots := by omega
  have free2 : (y :: xs).length < slots := free
  refine from_pc run.pc ?_
  go_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨load16, load8, load0, ?_⟩
  go_append user code quiet text run b free1 here 8625712 y r.second.1 r.second.2.1 r.second.2.2
  go_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨load16, load8, load0, ?_⟩
  go_append user code quiet text run b free2 here 8625712 x r.first.1 r.first.2.1 r.first.2.2
  have k := b.stage.kept
  have ret := known% k 120 8 link
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide),
    by rwa [show readLE _ (sp + 120#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b⟩

/-- The method returns the error of the first call. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(120, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64Tuck)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 37) sp g s ∨ Runs (here + 77) sp g s) (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 7 ∧ u.regs 3 = s.regs 6 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 120 8 link
  rcases run with run | run <;>
  · refine from_pc run.pc ?_
    go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run [ret, BitVec.add_assoc]
    exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide),
      by rwa [show readLE s.mem (sp + 120#64) 8 = link from ret],
      ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.Tuck
