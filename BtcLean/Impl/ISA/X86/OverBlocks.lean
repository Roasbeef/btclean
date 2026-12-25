import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The blocks of btcd's OverN on x86-64

  OverN reads the item at one index and pushes a copy, several times. It returns
  a script error if the stack has no such item.
-/

namespace BtcLean.Impl.ISA.X86.Over

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64OverNBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨128, 16⟩

/-- The words that the loop keeps: the index, the stack and the return
address. -/
def kept (link stk : Word) (i : Nat) : Segwit.Fields :=
  [(64, 4, (BitVec.ofNat 32 i).zeroExtend 64), (136, 8, stk), (128, 8, link)]

/-- The registers at the test of the loop. -/
structure Test (stk : Word) (i k : Nat) (r : Nat → Word) : Prop where
  /-- The stack object. -/
  stack : r 0 = stk
  /-- The index. -/
  index : (r 2).truncate 32 = BitVec.ofNat 32 i
  /-- The number of copies that are left. -/
  left : (r 3).truncate 32 = BitVec.ofNat 32 k

/-- The registers that hold the item, together with those of the loop. -/
structure Loaded (stk : Word) (i k : Nat) (x : Item) (r : Nat → Word) : Prop
    extends Test stk i k r where
  /-- The address of the item. -/
  ptr : r 10 = x.ptr
  /-- Its length. -/
  size : r 11 = word x.bytes.length
  /-- Its capacity. -/
  room : r 8 = word x.cap
  /-- There is no error. -/
  fine : r 1 = 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d cost i k n : Nat} {I : Word → Prop} {start first : Memory} {xs hi lo : List Item}
  {x : Item} {rs : List (Word × Nat)} {l : Segwit.Fields} {s : State}

/-- The index as the code computes it. -/
theorem index_low {v : Word} (count : v.truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) :
    (((v + v).truncate 32).zeroExtend 64 + -1).truncate 32 = BitVec.ofNat 32 (2 * n - 1) := by
  have eq : BitVec.ofNat 32 (2 * n - 1) = BitVec.ofNat 32 n + BitVec.ofNat 32 n - 1 := by
    bv_omega
  rw [eq, ← count]
  bv_decide

/-- The method computes the index and goes to the test of its loop. -/
theorem opens
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(128, 8, link)] cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64OverN)) (user : Canonical p)
    (run : Runs here (sp + word 128) g s) (at_ : s.regs 0 = stk)
    (count : (s.regs 3).truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) (small : n < 2 ^ 31) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots (kept link stk (2 * n - 1))
        cost xs u.mem ∧ Runs (here + 112) sp g u ∧ Test stk (2 * n - 1) n u.regs := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 128 120 [(128, 8, link)]
  rw [count, count_int small, ite_eq_right (by simp; omega)]
  go_step text run [at_]
  go_put user code h text 136 8 stk rfl
  go_step text run []
  refine h.put user code 64 4 (x := (BitVec.ofNat 32 (2 * n - 1)).zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => ?_) fun m h text => ?_
  · exact (read_low _ _ _).trans (congrArg _ ((low_half _).trans (index_low count some')))
  go_step text run []
  exact ⟨by dsimp only; decide, _, .refl, b.turn h, ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    at_, (low_half _).trans (index_low count some'), count⟩

/-- The loop is over, and the method returns nil. -/
theorem stops
    (b : StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64OverN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 112) sp g s)
    (count : (s.regs 3).truncate 32 = 0#32) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.mem = s.mem ∧ u.regs 0 = 0 ∧
      u.regs 3 = 0 := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 128 8 link
  refine from_pc run.pc ?_
  go_step text run [count]
  rw [ite_eq_left (by decide)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 120 8 (by decide), k.get user 128 8 (by decide),
    by rwa [show readLE s.mem (sp + 128#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The method compares the index with the length of the stack. -/
theorem compares
    (b : StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64OverN)) (user : Canonical p)
    (run : Runs (here + 112) sp g s) (r : Test stk i (k + 1) s.regs)
    (small : i < 2 ^ 31 ∧ k + 1 < 2 ^ 31) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots
        ((68, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64) :: kept link stk i) cost xs u.mem ∧
      Test stk i (k + 1) u.regs ∧
      (xs.length ≤ i ∧ Runs (here + 197) sp g u ∨
        i < xs.length ∧ Runs (here + 141) sp g u ∧ u.regs 8 = word xs.length) := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r.left]
  rw [count_int small.2, ite_eq_right (by simp)]
  go_step text run [r.left]
  refine h.put user code 68 4 (x := (BitVec.ofNat 32 (k + 1)).zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => ?_) fun m h text => ?_
  · exact (read_low _ _ _).trans (congrArg _ r.left)
  have b := b.turn h
  go_step text run [r.stack, r.index]
  refine ⟨by simpa using user.read (b.owned.fixed.1.1.field 0 1 (by decide)), ?_⟩
  rw [count_int small.1, ite_eq_right (by simp)]
  go_step text run [r.stack, r.index, b.holds.count]
  refine ⟨(b.loads user).2.1, ?_⟩
  have few := b.holds.room
  have fit := b.owned.small
  have len : (word xs.length).truncate 32 = BitVec.ofNat 32 xs.length := by simp [word]
  have run' {pc : Word} {f : Flags} {m : Memory} :
      Runs pc sp g ⟨pc, put s.regs 8 (word xs.length), f, m, s.fsBase⟩ :=
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩
  rw [len, count_int (by omega), count_int small.1]
  by_cases short : xs.length ≤ i
  · rw [ite_eq_left (by simpa using short)]
    exact ⟨by dsimp only; decide, _, .refl, b, ⟨r.stack, r.index, r.left⟩, .inl ⟨short, run'⟩⟩
  rw [ite_eq_right (by simpa using short)]
  exact ⟨by dsimp only; decide, _, .refl, b, ⟨r.stack, r.index, r.left⟩,
    .inr ⟨by omega, run', rfl⟩⟩

/-- The method reads the record of the item. -/
theorem reads
    (b : StackStage p H layout rs sp g depth I start first stk main slots l cost (hi ++ x :: lo)
      s.mem)
    (code : Linked p I start (here, btcdAMD64OverN)) (user : Canonical p)
    (run : Runs (here + 141) sp g s) (r : Test stk i k s.regs)
    (count : s.regs 8 = word (hi ++ x :: lo).length) (index : i = hi.length) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 288) sp g u ∧
      Loaded stk i k x u.regs := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  have few := b.holds.room
  have fit := b.owned.small
  have ⟨above, own, order, item⟩ := b.above
  have at_ : ((s.regs 2).truncate 32).signExtend 64 = word hi.length :=
    index_word (by rw [r.index, index, count_int (by
      rw [List.length_append, List.length_cons] at few
      omega)])
  refine from_pc run.pc ?_
  go_step text 288 run [r.stack, count, at_, above, own]
  rw [order, ite_eq_right (by decide)]
  go_step text 288 run [r.stack, b.holds.table, Nip.triple, Nip.octuple, Nip.below_slot]
  have inside := (b.owned.slot (d := lo.length) (by
    rw [List.length_append, List.length_cons] at few
    omega)).read
  refine ⟨user.read b.owned.fixed.1.1, user.read (inside.field 0 8 (by decide)),
    user.read (inside.field 8 8 (by decide)), user.read (inside.field 16 8 (by decide)), ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, rfl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨⟨r.stack, r.index, r.left⟩, item.1, item.2.1, item.2.2, rfl⟩⟩

/-- The method pushes the copy and counts it. -/
theorem pushes
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      ((68, 4, (BitVec.ofNat 32 (k + 1)).zeroExtend 64) :: kept link stk i) cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64OverN)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 288) sp g s)
    (r : Loaded stk i (k + 1) x s.regs) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs (here + 112) sp g u ∧ Test stk i k u.regs ∧
      StackStage p H layout rs sp g depth I start first stk main slots (kept link stk i) cost
        (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  obtain rfl := r.stack
  go_step text run [r.fine]
  rw [ite_eq_right (by decide)]
  go_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨load16, load8, load0, ?_⟩
  go_append user code quiet text run b free here 8623472 x r.ptr r.size r.room
  go_step text 112 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, r.index, by simpa [put] using less_low r.left⟩, b.forget fun _ mem => .tail _ mem⟩

/-- The method builds the error in its frame and converts it. -/
theorem complains (b : Stage p H layout rs sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64OverN)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 197) sp g s) (sub : ∀ q ∈ [(128, 8, link)], q ∈ l) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(112, 8, word 31), (104, 8, ptr), (96, 8, word 28), (128, 8, link)] 0 m ∧
      Enters btcdAMD64ConvTBase (here + 244) sp g m u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
      u.regs 3 = sp + word 96 := by
  have ex := code.1
  have k := (b.forget sub).kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code k text 96 8 (word 28) rfl
  go_step text run []
  go_put user code k text 104 8 (here + 3324022#64) rfl
  go_step text run []
  go_put user code k text 112 8 (word 31) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2778432#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The method returns the converted error. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(128, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OverN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 244) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.mem = s.mem ∧
      u.regs 0 = btcdAMD64ErrorITabBase ∧ u.regs 3 = s.regs 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 128 8 link
  refine from_pc run.pc ?_
  go_step text run []
  refine ⟨k.get user 64 4 (by decide), k.get user 68 4 (by decide), k.get user 136 8 (by decide),
    ?_⟩
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 120 8 (by decide), k.get user 128 8 (by decide),
    by rwa [show readLE s.mem (sp + 128#64) 8 = link from ret],
    ret, rfl, run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.Over
