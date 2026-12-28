import BtcLean.Impl.ISA.RV64.EngineLate
import BtcLean.Impl.ISA.RV64.EngineProgramLeave
import BtcLean.Impl.ISA.RV64.FetchAllBlocks

/-!
  # The blocks of NewEngine that ask for the signature hashes on RV64

  The engine holds a witness program and the caller passed no cached hashes.
  NewEngine calls fetchPrevOuts, stores the table in the engine, tests that
  every input has an output, calls newTxSigHashes, stores its result in the
  engine and returns. Each block between two calls is symbolic.

  Checked claims:
  * NewEngine passes the transaction and the caller's fetcher.
  * With an output for each input it passes the transaction and the table.
  * It returns the engine and a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.SigHashes (body counter eightfold nextRow lined_word)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The words of its frame that NewEngine reads after the test for a witness
program. The offsets start at the stack pointer. -/
abbrev lateFields (vm link itab obj tx : Word) : Fields :=
  [(192, 8, vm), (280, 8, itab), (288, 8, obj), (232, 8, tx), (264, 8, 0), (0, 8, link)]

/-- The code of NewEngine. -/
abbrev engineCode : Word × Array (BitVec 8) := (btcdRV64NewEngineBase, btcdRV64NewEngine)

variable {p : Permissions} {H : GoHeap} {sp g vm link itab obj tx q n x : Word} {D cost k : Nat}
  {I : Word → Prop} {start model : Memory} {s : State}

/-- The write barrier is off for each frame of NewEngine. -/
abbrev Quiet (p : Permissions) (H : GoHeap) (sp g : Word) (D : Nat) (I : Word → Prop)
    (start : Memory) : Prop :=
  DataAccess p.readable btcdRV64Barrier 4 ∧
    ∀ m, GoFrame p H ⟨sp, D, 296⟩ g I start m → readLE m btcdRV64Barrier 4 = 0

/-- The engine holds a program and there are no cached hashes, so NewEngine
fetches all spent outputs. -/
theorem lateFetch (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (btcdRV64NewEngineBase + 1550)
      (lateFields vm link itab obj tx) cost s) (lined : vm.toNat % 8 = 0)
    (r5 : s.regs 5 = vm) (r10 : s.regs 10 = tx) (program : readLE model (vm + 392) 8 ≠ 0) :
    CheckedArrives p s fun u =>
      Late p H sp g D I start vm model FetchAll.fetch (lateFields vm link itab obj tx) cost u ∧
        u.regs 1 = btcdRV64NewEngineBase + 1572 ∧ u.regs 10 = tx ∧ u.regs 11 = itab ∧
        u.regs 12 = obj := by
  have run := h.ready
  refine from_pc run.pc ?_
  have text := code.now run.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (vm + 392) 8 ≠ 0 := by
    rw [h.bytes.read 392 8 (by decide)]
    exact program
  have a1 : readLE s.mem (sp + 264) 8 = 0 := run.know (264, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 280) 8 = itab := run.know (280, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 288) 8 = obj := run.know (288, 8, _) (by simp)
  rv_window text ex
  simp only [r5]
  refine ⟨⟨lined_word (k := 392) lined rfl, h.own.read.field 392 8 (by decide)⟩, ?_⟩
  rw [ite_eq_right (by simpa using a0)]
  rv_window text ex
  simp only [run.stack, a1]
  refine ⟨run.get (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [run.stack, a2, a3]
  exact ⟨run.get (by decide), run.get (by decide), _, .refl,
    h.goto ⟨by dsimp only; decide, run.stack, run.thread⟩ rfl fun _ => id,
    by change _ + _ = _; decide, r10, rfl, rfl⟩

/-- The registers at the test of the loop over the table. -/
structure RowRegs (tx q n : Word) (k : Nat) (s : State) : Prop where
  /-- The table. -/
  table : s.regs 7 = q
  /-- Its length. -/
  count : s.regs 11 = n
  /-- Its capacity. -/
  room : s.regs 12 = n
  /-- The transaction. -/
  body : s.regs 6 = tx
  /-- The index of the next entry. -/
  index : s.regs 8 = word k
  /-- Its place. -/
  row : s.regs 10 = q + word (8 * k)

/-- NewEngine stores the table in the engine. The table has an entry for each
input, so NewEngine tests the entries. -/
theorem lateStore (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (btcdRV64NewEngineBase + 1572)
      (lateFields vm link itab obj tx) cost s) (lined : vm.toNat % 8 = 0)
    (r10 : s.regs 10 = q) (r11 : s.regs 11 = n) (r12 : s.regs 12 = n)
    (quiet : Quiet p H sp g D I start) (cell : DataAccess p.readable (tx + 16) 8 ∧
      ∀ m, GoFrame p H ⟨sp, D, 296⟩ g I start m → readLE m (tx + 16) 8 = n) :
    CheckedArrives p s fun u =>
      Late p H sp g D I start vm (withOutputs model vm q n n) (btcdRV64NewEngineBase + 1782)
        (lateFields vm link itab obj tx) cost u ∧
        u.mem = withOutputs s.mem vm q n n ∧ RowRegs tx q n 0 u := by
  have run := h.ready
  refine from_pc run.pc ?_
  have text := code.now run.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 192) 8 = vm := run.know (192, 8, _) (by simp)
  have field (off : Nat) (even : off % 8 = 0) (fits : off + 8 ≤ 440) :
      DataAccess p.writable (vm + word off) 8 :=
    ⟨lined_word lined even, h.own.write.field off 8 fits⟩
  rv_window text ex
  simp only [run.stack, a0, r11]
  refine ⟨run.get (by decide), field 112 rfl (by decide), ?_⟩
  have h1 := h.wrote (b := 0) (off := 112) (w := n)
    (t := ⟨0, s.regs, storeLE 8 s.mem (vm + word 112) n⟩) ⟨rfl, run.stack, run.thread⟩ rfl
    (by decide) (by decide)
  have text := code.now h1.ready.locals.frame
  rv_window text ex
  simp only [r12]
  refine ⟨field 120 rfl (by decide), ?_⟩
  have h2 := h1.wrote (b := 0) (off := 120) (w := n)
    (t := ⟨0, s.regs, storeLE 8 (storeLE 8 s.mem (vm + word 112) n) (vm + word 120) n⟩)
    ⟨rfl, run.stack, run.thread⟩ rfl (by decide) (by decide)
  have text := code.now h2.ready.locals.frame
  rv_window text ex
  rw [show btcdRV64NewEngineBase + (8263214#64 + -606) = btcdRV64Barrier by decide,
    quiet.2 _ h2.ready.locals.frame, ite_eq_left (by decide)]
  refine ⟨quiet.1, ?_⟩
  rv_window text ex
  simp only [r10]
  refine ⟨field 104 rfl (by decide), ?_⟩
  have h3 := h2.wrote (b := 0) (off := 104) (w := q)
    (t := ⟨0, s.regs, withOutputs s.mem vm q n n⟩) ⟨rfl, run.stack, run.thread⟩ rfl (by decide)
    (by decide)
  have text := code.now h3.ready.locals.frame
  have a1 : readLE (withOutputs s.mem vm q n n) (sp + 232) 8 = tx :=
    h3.ready.know (232, 8, _) (by simp)
  have a2 := cell.2 _ h3.ready.locals.frame
  change CheckedArrives p ⟨_, _, withOutputs s.mem vm q n n⟩ _
  rv_window text ex
  simp only [run.stack, a1, a2, r11]
  refine ⟨run.get (by decide), cell.1, ?_⟩
  rw [ite_eq_right (by simp)]
  rv_window text ex
  exact ⟨_, .refl, h3.goto ⟨by dsimp only; decide, run.stack, run.thread⟩ rfl fun _ => id, rfl,
    ⟨r10, r11, r12, rfl, rfl, r10.trans (BitVec.add_zero _).symm⟩⟩

/-- An entry that is not nil leads to the next one. -/
theorem lateNext (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (btcdRV64NewEngineBase + 1782)
      (lateFields vm link itab obj tx) cost s) (regs : RowRegs tx q n k s)
    (few : n.toNat < 2 ^ 63) (lt : k < n.toNat) (cell : DataAccess p.readable (q + word (8 * k)) 8)
    (some : readLE s.mem (q + word (8 * k)) 8 ≠ 0) :
    CheckedArrives p s fun u =>
      Late p H sp g D I start vm model (btcdRV64NewEngineBase + 1782)
        (lateFields vm link itab obj tx) cost u ∧ u.mem = s.mem ∧ RowRegs tx q n (k + 1) u := by
  have run := h.ready
  refine from_pc run.pc ?_
  have text := code.now run.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by
    rw [regs.index, regs.count, decide_eq_true_iff, Int.not_le, counter few lt.le]; exact lt)]
  rv_window text ex
  simp only [regs.row]
  refine ⟨cell, ?_⟩
  rw [ite_eq_left (by simpa using some)]
  rv_until text ex 1782
  simp only [regs.index]
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, run.stack, run.thread⟩ rfl fun _ => id, rfl,
    ⟨regs.table, regs.count, regs.room, regs.body, (BitVec.ofNat_add k 1).symm,
      (BitVec.add_assoc _ _ _).symm.trans (nextRow _ _)⟩⟩

/-- After the last entry NewEngine passes the transaction and the table to
newTxSigHashes. -/
theorem lateAsk (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (btcdRV64NewEngineBase + 1782)
      (lateFields vm link itab obj tx) cost s) (regs : RowRegs tx q n k s) (last : word k = n) :
    CheckedArrives p s fun u =>
      Late p H sp g D I start vm model SigHashes.body (lateFields vm link itab obj tx) cost u ∧
        u.mem = s.mem ∧ u.regs 1 = btcdRV64NewEngineBase + 1810 ∧ u.regs 10 = tx ∧
        u.regs 11 = q ∧ u.regs 12 = n ∧ u.regs 13 = n := by
  have run := h.ready
  refine from_pc run.pc ?_
  have text := code.now run.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_left (by rw [regs.index, regs.count, last, decide_eq_true_iff])]
  rv_window text ex
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, run.stack, run.thread⟩ rfl fun _ => id, rfl,
    by change _ + _ = _; decide, regs.body, regs.table, regs.count, regs.room⟩

/-- NewEngine stores the hashes in the engine and returns the engine with a nil
error. -/
theorem lateReturn (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (btcdRV64NewEngineBase + 1810)
      (lateFields vm link itab obj tx) cost s) (lined : vm.toNat % 8 = 0) (r10 : s.regs 10 = x)
    (quiet : Quiet p H sp g D I start) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u =>
      Late p H sp g D I start vm (storeLE 8 model (vm + 96) x) 0 [] cost
        ⟨0, s.regs, u.mem⟩ ∧ (u.pc = link ∧ u.regs 2 = sp + word 200 ∧ u.regs 27 = g) ∧
        u.regs 10 = vm ∧ u.regs 11 = 0 ∧ u.regs 12 = 0 := by
  have run := h.ready
  refine from_pc run.pc ?_
  have text := code.now run.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 192) 8 = vm := run.know (192, 8, _) (by simp)
  rv_window text ex
  rw [show btcdRV64NewEngineBase + (8263442#64 + -834) = btcdRV64Barrier by decide,
    quiet.2 _ run.locals.frame, ite_eq_right (by decide)]
  refine ⟨quiet.1, ?_⟩
  rv_window text ex
  simp only [run.stack, a0]
  refine ⟨run.get (by decide), ?_⟩
  rv_window text ex
  simp only [r10]
  refine ⟨⟨lined_word lined rfl, h.own.write.field 96 8 (by decide)⟩, ?_⟩
  have h1 := h.wrote (b := 0) (off := 96) (w := x)
    (t := ⟨0, s.regs, storeLE 8 s.mem (vm + word 96) x⟩) ⟨rfl, run.stack, run.thread⟩ rfl
    (by decide) (by decide)
  have text := code.now h1.ready.locals.frame
  have a1 : readLE (storeLE 8 s.mem (vm + word 96) x) sp 8 = link :=
    (congrArg (readLE _ · 8) (BitVec.add_zero sp)).symm.trans (h1.ready.know (0, 8, _) (by simp))
  rv_window text ex
  change CheckedArrives p ⟨btcdRV64NewEngineBase + 1760#64, _, _⟩ _
  rv_window text ex
  simp only [run.stack, a1]
  refine ⟨(run.linkGet (link := link) (by simp) (by decide)).1,
    h1.goto ⟨rfl, run.stack, run.thread⟩ rfl (List.forall_mem_nil _),
    ⟨even, rfl, run.thread⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.NewEngine
