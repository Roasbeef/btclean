import BtcLean.Impl.ISA.LoopPick
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.NipBlocks
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The blocks of OP_PICK on x86-64

  The function pops the index with PopInt and limits it to 32 bits. The compiler
  put the code of the read, of the push and of the error into the function.
-/

namespace BtcLean.Impl.ISA.X86.Pick

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64OpPickBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨120, 40⟩

/-- The words that the function keeps: the engine and the return address. -/
abbrev kept (link vm : Word) : Segwit.Fields := [(160, 8, vm), (120, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm main link : Word} {n : Int}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)}
  {xs hi lo : List Item} {x : Item} {s : State}

/-- The function opens its frame and calls PopInt. -/
theorem asks (b : Stage p H layout rs sp g depth I start first [(120, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpPick)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 120) g s) (at_ : s.regs 6 = vm) (read : Span p.readable vm 1) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (kept link vm) 0 m ∧
      Enters btcdAMD64StackPopIntBase (here + 40) sp g m u ∧ u.regs 0 = vm + 288 := by
  subst at_
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 120 112 [(120, 8, link)]
  go_put user code h text 160 8 (s.regs 6) rfl
  go_step text run []
  refine ⟨user.read read, ?_⟩
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The function returns the error of PopInt. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(120, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpPick)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 40) sp g s) (bad : s.regs 3 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 3 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 120 8 link
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide),
    by rwa [show readLE s.mem (sp + 120#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The function compares the index with the length of the stack. -/
theorem finds
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots (kept link vm)
      cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64OpPick)) (user : Canonical p)
    (run : Runs (here + 40) sp g s)
    (value : s.regs 0 = BitVec.ofInt 64 n) (nil : s.regs 3 = 0) (small : n.natAbs < 2 ^ 31) :
    CheckedArrives p s fun u => u.mem = s.mem ∧
      ((n < 0 ∨ (xs.length : Int) ≤ n) ∧ Runs (here + 103) sp g u ∨
        (0 ≤ n ∧ n < xs.length) ∧ Runs (here + 179) sp g u ∧ u.regs 2 = vm ∧
          u.regs 8 = word xs.length ∧ u.regs 0 = BitVec.ofInt 64 n) := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w160 := known% h 160 8 vm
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
  have narrow : ((BitVec.ofInt 64 n).truncate 32).toInt = n := Loop.low_index small
  go_step text 103 179 run [value, narrow]
  by_cases low : n < 0
  · rw [ite_eq_left (by simpa using low)]
    exact ⟨by dsimp only; decide, _, .refl, rfl,
      .inl ⟨.inl low, rfl, run.stack, run.thread, run.low, run.high⟩⟩
  rw [ite_eq_right (by simpa using low)]
  have fit := b.owned.small
  have few := b.holds.room
  have count := b.holds.count
  have ⟨_, load8, _⟩ := b.loads user
  have e8 : vm + 288 + 8 = vm + 296 := by bv_decide
  rw [e8] at load8 count
  have len : (word xs.length).truncate 32 = BitVec.ofNat 32 xs.length := by simp [word]
  go_step text 103 179 run [w160, count, value, narrow, len,
    count_int (show xs.length < 2 ^ 31 by omega)]
  refine ⟨h.get user 160 8 (by decide), load8, ?_⟩
  by_cases short : (xs.length : Int) ≤ n
  · rw [ite_eq_right (by simpa using short)]
    exact ⟨by dsimp only; decide, _, .refl, rfl,
      .inl ⟨.inr short, rfl, run.stack, run.thread, run.low, run.high⟩⟩
  rw [ite_eq_left (by simpa using short)]
  exact ⟨by dsimp only; decide, _, .refl, rfl,
    .inr ⟨by omega, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, value⟩⟩

/-- The function reads the record of the item. -/
theorem reads
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots (kept link vm)
      cost (hi ++ x :: lo) s.mem)
    (code : Linked p I start (here, btcdAMD64OpPick)) (user : Canonical p)
    (run : Runs (here + 179) sp g s) (r2 : s.regs 2 = vm)
    (r8 : s.regs 8 = word (hi ++ x :: lo).length) (index : s.regs 0 = word hi.length) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 240) sp g u ∧ u.regs 2 = vm ∧
      u.regs 10 = x.ptr ∧ u.regs 11 = word x.bytes.length ∧ u.regs 8 = word x.cap := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have few := b.holds.room
  have fit := b.owned.small
  have ⟨above, own, order, item⟩ := b.above
  rw [List.length_append, List.length_cons] at few
  refine from_pc run.pc ?_
  have low : (word hi.length).truncate 32 = BitVec.ofNat 32 hi.length := by simp [word]
  go_step text 240 run [r2, r8, index, low, count_wide (show hi.length < 2 ^ 31 by omega), above,
    own]
  rw [order, ite_eq_right (by decide)]
  have ⟨s0, s8, s16⟩ := Nip.below_slot main lo.length
  go_step text 240 run [r2, b.holds.table, Nip.triple, Nip.octuple, s0, s8, s16]
  have inside := (b.owned.slot (d := lo.length) (by omega)).read
  exact ⟨(b.loads user).2.2, user.read (inside.field 0 8 (by decide)),
    user.read (inside.field 8 8 (by decide)), user.read (inside.field 16 8 (by decide)),
    by dsimp only; decide, _, .refl, rfl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, r2, item.1,
    item.2.1, item.2.2⟩

/-- The function pushes the copy and returns nil. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first (vm + 288) main slots (kept link vm)
      cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64OpPick)) (user : Canonical p)
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 240) sp g s) (r2 : s.regs 2 = vm)
    (ptr : s.regs 10 = x.ptr) (size : s.regs 11 = word x.bytes.length)
    (room : s.regs 8 = word x.cap) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.regs 0 = 0 ∧
      StackStage p H layout rs sp g depth I start first (vm + 288) main slots (kept link vm)
        cost (x :: xs) u.mem := by
  subst r2
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have ⟨load16, load8, load0⟩ := b.loads user
  have limit := b.holds.limit
  have count := b.holds.count
  have e8 : s.regs 2 + 288 + 8 = s.regs 2 + 296 := by bv_decide
  have e16 : s.regs 2 + 288 + 16 = s.regs 2 + 304 := by bv_decide
  rw [e8] at load8 count
  rw [e16] at load16 limit
  refine from_pc run.pc ?_
  go_step text run [limit, count, b.holds.table, next_count]
  refine ⟨load16, load8, load0, ?_⟩
  go_append user code quiet text run b free here 8673904 x ptr size room
  have k := b.stage.kept
  have ret := known% k 120 8 link
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide),
    by rwa [show readLE _ (sp + 120#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b⟩

/-- The function builds the error in its frame and converts it. -/
theorem complains (b : Stage p H layout rs sp g depth I start first [(120, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpPick)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 103) sp g s) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(104, 8, word 31), (96, 8, ptr), (88, 8, word 28), (120, 8, link)] 0 m ∧
      Enters btcdAMD64ConvTBase (here + 150) sp g m u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
      u.regs 3 = sp + word 88 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code h text 88 8 (word 28) rfl
  go_step text run []
  go_put user code h text 96 8 _ rfl
  go_step text run []
  go_put user code h text 104 8 (word 31) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2828864#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The function returns the converted error. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(120, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpPick)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 150) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧ u.mem = s.mem ∧
      u.regs 0 = btcdAMD64ErrorITabBase := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 120 8 link
  have table : here + (3592800 : Word) = btcdAMD64ErrorITabBase := by decide
  refine from_pc run.pc ?_
  go_step text run []
  refine ⟨k.get user 160 8 (by decide), ?_⟩
  go_step text run [table]
  go_step text run [table, ret, BitVec.add_assoc]
  exact ⟨k.get user 112 8 (by decide), k.get user 120 8 (by decide),
    by rwa [show readLE s.mem (sp + 120#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.Pick
