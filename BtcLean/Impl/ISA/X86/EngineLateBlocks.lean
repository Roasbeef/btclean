import BtcLean.Impl.ISA.SpentTable
import BtcLean.Impl.ISA.X86.EngineLate
import BtcLean.Impl.ISA.X86.FetchAllBlocks
import BtcLean.Impl.ISA.X86.SigHashesFill

/-!
  # The blocks of NewEngine that ask for the signature hashes on x86-64

  The engine holds a witness program and the caller passed no cached hashes.
  NewEngine calls fetchPrevOuts, stores the table in the engine, tests that
  every input has an output, calls newTxSigHashes, stores its result in the
  engine and returns. Each block between two calls is symbolic.

  Checked claims:
  * NewEngine passes the transaction and the caller's fetcher.
  * With an output for each input it passes the transaction and the table.
  * It returns the engine and a nil error.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (withOutputs)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.FetchAll (fetch)
open BtcLean.Impl.ISA.X86.SigHashes (body counter eightfold)
open BtcLean.Impl.ISA.X86.Taproot (ReadyIn below view zeroAdd addZero)

set_option maxRecDepth 32768

/-- The words of its frame that NewEngine reads after the test for a witness
program. The offsets start at the stack pointer. -/
abbrev lateFields (vm bp link itab obj tx : Word) : Fields :=
  [(176, 8, vm), (184, 8, bp), (192, 8, link), (200, 8, itab), (208, 8, obj), (240, 8, tx),
    (272, 8, 0)]

variable {p : Permissions} {H : GoHeap} {sp g vm bp link itab obj tx q n x : Word} {D cost k : Nat}
  {I : Word → Prop} {start model : Memory} {s : State}

/-- The code of NewEngine. -/
abbrev engineCode : Word × Array (BitVec 8) := (btcdAMD64NewEngineBase, btcdAMD64NewEngine)

/-- The engine holds a program and there are no cached hashes, so NewEngine
fetches all spent outputs. -/
theorem lateFetch (user : Canonical p) (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (Runs (btcdAMD64NewEngineBase + 2063) sp g)
      (lateFields vm bp link itab obj tx) cost s) (deep : 8 ≤ D)
    (r3 : s.regs 3 = vm) (r0 : s.regs 0 = tx) (program : readLE model (vm + 392) 8 ≠ 0) :
    CheckedArrives p s fun u =>
      Late p H sp g D I start vm model (Calls fetch (btcdAMD64NewEngineBase + 2111) sp g)
        (lateFields vm bp link itab obj tx) cost u ∧ u.regs 0 = tx ∧ u.regs 3 = itab ∧
        u.regs 1 = obj := by
  have run := h.ready.run
  refine from_pc run.pc ?_
  have text := code.now h.ready.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (vm + 392) 8 ≠ 0 := by
    rw [h.bytes.read 392 8 (by decide)]
    exact program
  have a1 : readLE s.mem (sp + 272) 8 = 0 := h.ready.know (272, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 200) 8 = itab := h.ready.know (200, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 208) 8 = obj := h.ready.know (208, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, r3]
  refine ⟨user.read (h.own.read.field 392 8 (by decide)), ?_⟩
  rw [ite_eq_right (by simpa using a0)]
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  refine ⟨h.ready.get user (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, a2, a3]
  refine ⟨h.ready.get user (by decide), h.ready.get user (by decide),
    below user h.ready.locals.frame deep, by dsimp only; decide, _, .refl,
    h.called deep (enters% run) (by decide) (of_decide_eq_true rfl), r0, rfl, rfl⟩

/-- The registers at the test of the loop over the table. -/
structure RowRegs (tx q n : Word) (k : Nat) (s : State) : Prop where
  /-- The table. -/
  table : s.regs 0 = q
  /-- Its length. -/
  count : s.regs 3 = n
  /-- Its capacity. -/
  room : s.regs 1 = n
  /-- The transaction. -/
  body : s.regs 6 = tx
  /-- The index of the next entry. -/
  index : s.regs 7 = word k

/-- NewEngine stores the table in the engine. The table has an entry for each
input, so NewEngine tests the entries. -/
theorem lateStore (user : Canonical p) (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (Runs (btcdAMD64NewEngineBase + 2111) sp g)
      (lateFields vm bp link itab obj tx) cost s)
    (r0 : s.regs 0 = q) (r3 : s.regs 3 = n) (r1 : s.regs 1 = n)
    (flag : Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4)
    (quiet : readLE start btcdAMD64Barrier 4 = 0)
    (cell : Span (fun x => p.readable x ∧ I x) (tx + 16) 8) (count : readLE start (tx + 16) 8 = n) :
    CheckedArrives p s fun u =>
      Late p H sp g D I start vm (withOutputs model vm q n n)
        (Runs (btcdAMD64NewEngineBase + 2379) sp g) (lateFields vm bp link itab obj tx) cost u ∧
        u.mem = withOutputs s.mem vm q n n ∧ RowRegs tx q n 0 u := by
  have run := h.ready.run
  refine from_pc run.pc ?_
  have text := code.now h.ready.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 176) 8 = vm := h.ready.know (176, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a0, r3]
  refine ⟨h.ready.get user (by decide), user.write (h.own.write.field 112 8 (by decide)), ?_⟩
  have h1 := h.wrote (d := fun _ => True) (off := 112) (w := n)
    (t := ⟨0, s.regs, s.flags, storeLE 8 s.mem (vm + 112) n, s.fsBase⟩) trivial rfl (by decide)
    (by decide)
  have text := code.now h1.ready.locals.frame
  x86_block text
  simp only [zeroAdd, r1]
  refine ⟨user.write (h.own.write.field 120 8 (by decide)), ?_⟩
  have h2 := h1.wrote (d := fun _ => True) (off := 120) (w := n)
    (t := ⟨0, s.regs, s.flags, storeLE 8 (storeLE 8 s.mem (vm + 112) n) (vm + 120) n, s.fsBase⟩)
    trivial rfl (by decide) (by decide)
  have text := code.now h2.ready.locals.frame
  have a1 := (h2.ready.locals.frame.read (flag.mono fun _ h => h.2)).trans quiet
  dsimp only at a1
  x86_block text
  rw [show btcdAMD64NewEngineBase + (2127#64 + (7#64 + 8762714)) = btcdAMD64Barrier from rfl, a1,
    ite_eq_left (by decide)]
  refine ⟨user.read (flag.mono fun _ h => h.1), ?_⟩
  x86_block text
  simp only [zeroAdd, r0]
  refine ⟨user.write (h.own.write.field 104 8 (by decide)), ?_⟩
  have h3 := h2.wrote (d := fun _ => True) (off := 104) (w := q)
    (t := ⟨0, s.regs, s.flags, withOutputs s.mem vm q n n, s.fsBase⟩)
    trivial rfl (by decide) (by decide)
  have text := code.now h3.ready.locals.frame
  have a2 : readLE (withOutputs s.mem vm q n n) (sp + 240) 8 = tx :=
    h3.ready.know (240, 8, _) (by simp)
  have a3 := (h3.ready.locals.frame.read (cell.mono fun _ h => h.2)).trans count
  dsimp only at a3
  unfold withOutputs at text a2 a3
  x86_block text
  simp only [zeroAdd, run.stack, a2, a3, r3]
  refine ⟨h.ready.get user (by decide), user.read (cell.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by simp)]
  x86_block text 2379
  exact ⟨by dsimp only; decide, _, .refl,
    h3.goto ⟨rfl, run.stack, run.thread, run.low, run.high⟩ rfl fun _ => id, rfl,
    ⟨r0, r3, r1, rfl, rfl⟩⟩

/-- An entry that is not nil leads to the next one. -/
theorem lateNext (user : Canonical p) (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (Runs (btcdAMD64NewEngineBase + 2379) sp g)
      (lateFields vm bp link itab obj tx) cost s) (regs : RowRegs tx q n k s)
    (few : n.toNat < 2 ^ 63) (lt : k < n.toNat) (cell : Span p.readable (q + word (8 * k)) 8)
    (some : readLE s.mem (q + word (8 * k)) 8 ≠ 0) :
    CheckedArrives p s fun u =>
      Late p H sp g D I start vm model (Runs (btcdAMD64NewEngineBase + 2379) sp g)
        (lateFields vm bp link itab obj tx) cost u ∧ u.mem = s.mem ∧ RowRegs tx q n (k + 1) u := by
  have run := h.ready.run
  refine from_pc run.pc ?_
  have text := code.now h.ready.locals.frame
  have ex := code.1
  dsimp only at text ex
  have shift : q + (word k <<< 3) = q + word (8 * k) := by rw [eightfold]
  x86_block text
  rw [ite_eq_right (by
    rw [regs.index, regs.count, decide_eq_true_iff]
    exact not_le.mpr ((counter few lt.le).mpr lt))]
  x86_block text
  simp only [zeroAdd, addZero, regs.table, regs.index, shift]
  refine ⟨user.read cell, ?_⟩
  rw [ite_eq_left (by simpa using some)]
  x86_block text 2379
  exact ⟨by dsimp only; decide, _, .refl,
    h.goto ⟨rfl, run.stack, run.thread, run.low, run.high⟩ rfl fun _ => id, rfl,
    ⟨regs.table, regs.count, regs.room, regs.body, by
      change s.regs 7 + 1 = _
      rw [regs.index]
      exact (BitVec.ofNat_add k 1).symm⟩⟩

/-- After the last entry NewEngine passes the transaction and the table to
newTxSigHashes. -/
theorem lateAsk (user : Canonical p) (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (Runs (btcdAMD64NewEngineBase + 2379) sp g)
      (lateFields vm bp link itab obj tx) cost s) (regs : RowRegs tx q n k s)
    (last : k = n.toNat) (deep : 8 ≤ D) :
    CheckedArrives p s fun u =>
      Late p H sp g D I start vm model (Calls body (btcdAMD64NewEngineBase + 2412) sp g)
        (lateFields vm bp link itab obj tx) cost u ∧ u.mem = storeLE 8 s.mem (sp - 8)
          (btcdAMD64NewEngineBase + 2412) ∧ u.regs 0 = tx ∧ u.regs 3 = q ∧ u.regs 1 = n ∧
          u.regs 7 = n := by
  have run := h.ready.run
  refine from_pc run.pc ?_
  have text := code.now h.ready.locals.frame
  have ex := code.1
  dsimp only at text ex
  have small : (word k).toInt = n.toInt := by
    rw [last, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  x86_block text
  rw [ite_eq_left (by rw [regs.index, regs.count, small]; simp)]
  x86_block text
  simp only [run.stack]
  exact ⟨below user h.ready.locals.frame deep, by dsimp only; decide, _, .refl,
    h.called deep (enters% run) (by decide) (of_decide_eq_true rfl), rfl, regs.body, regs.table,
    regs.count, regs.room⟩

/-- NewEngine stores the hashes in the engine and returns the engine with a nil
error. -/
theorem lateReturn (user : Canonical p) (code : Linked p I start engineCode)
    (h : Late p H sp g D I start vm model (Runs (btcdAMD64NewEngineBase + 2412) sp g)
      (lateFields vm bp link itab obj tx) cost s) (r0 : s.regs 0 = x)
    (flag : Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4)
    (quiet : readLE start btcdAMD64Barrier 4 = 0) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u =>
      Late p H sp g D I start vm (storeLE 8 model (vm + 96) x) (fun _ => True) [] cost u ∧
        u.mem = storeLE 8 s.mem (vm + 96) x ∧ Runs link (sp + word 200) g u ∧ u.regs 5 = bp ∧
        u.regs 0 = vm ∧ u.regs 3 = 0 ∧ u.regs 1 = 0 := by
  have run := h.ready.run
  refine from_pc run.pc ?_
  have text := code.now h.ready.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 176) 8 = vm := h.ready.know (176, 8, _) (by simp)
  have a1 := (h.ready.locals.frame.read (flag.mono fun _ h => h.2)).trans quiet
  x86_block text
  rw [show btcdAMD64NewEngineBase + (2412#64 + (7#64 + 8762429)) = btcdAMD64Barrier from rfl, a1,
    ite_eq_right (by decide)]
  refine ⟨user.read (flag.mono fun _ h => h.1), ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine ⟨h.ready.get user (by decide), ?_⟩
  x86_block text
  simp only [zeroAdd, r0]
  refine ⟨user.write (h.own.write.field 96 8 (by decide)), ?_⟩
  have h1 := h.wrote (d := fun _ => True) (off := 96) (w := x)
    (t := ⟨0, s.regs, s.flags, storeLE 8 s.mem (vm + 96) x, s.fsBase⟩) trivial rfl (by decide)
    (by decide)
  have text := code.now h1.ready.locals.frame
  have a2 : readLE (storeLE 8 s.mem (vm + 96) x) (sp + 184) 8 = bp :=
    h1.ready.know (184, 8, _) (by simp)
  have a3 : readLE (storeLE 8 s.mem (vm + 96) x) (sp + 192) 8 = link :=
    h1.ready.know (192, 8, _) (by simp)
  iterate 3 x86_block text
  simp only [run.stack]
  rw [show sp + (184 + 8) = sp + 192 from rfl, a2, a3]
  refine ⟨h.ready.get user (by decide), h.ready.get user (by decide), canonical,
    h1.goto trivial rfl (List.forall_mem_nil _), ⟨rfl, rfl, run.thread, run.low, run.high⟩, ?_⟩
  exact rfl

end BtcLean.Impl.ISA.X86.NewEngine
