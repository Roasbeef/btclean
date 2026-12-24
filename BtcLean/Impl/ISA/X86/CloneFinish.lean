import BtcLean.Impl.ISA.X86.CloneBlocks
import BtcLean.Impl.ISA.X86.ExecuteCloneByte
import BtcLean.Impl.ISA.X86.ExecuteCloneResult

/-!
  # Between the loops of shallowCopyTx and its return on x86-64

  Checked claims:
  * Each loop starts with its counter at zero.
  * The routine asks for the output records after the first loop.
  * The routine copies the header to its result area and returns it in
    registers.
-/

namespace BtcLean.Impl.ISA.X86.Clone

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ins outs row : Word}
  {depth numIn numOut cost n : Nat} {I : Word → Prop} {start mem : Memory} {l : Fields}
  {version time : BitVec 32} {s : State}

/-- The first loop starts. -/
theorem enterInputs (h : Kept p H layout sp g depth I start mem
      ((32, 8, word numIn) :: header ins outs numIn numOut version time ++ args link tx) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (run : Runs (here + 266) sp g s) (rows : s.regs 0 = row)
    (head : Source p H ⟨sp, depth, layout.top⟩ mem tx 64)
    (many : readLE mem (tx + 16) 8 = word numIn) :
    CheckedArrives p s fun u => Runs (here + 320) sp g u ∧ u.regs 0 = row ∧ u.regs 1 = 0 ∧
      u.regs 2 = tx ∧ u.regs 6 = readLE mem (tx + 8) 8 ∧ u.regs 7 = word numIn ∧
      u.regs 8 = word numIn ∧
      Kept p H layout sp g depth I start mem
        (header ins outs numIn numOut version time ++ args link tx) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_store user code h text run 216 8 row rows
  have v1 : readLE _ (tx + 8) 8 = _ := h.load head 8 8 (by decide)
  go_step text run [known% h 240 8 tx, v1]
  refine ⟨h.get user 240 8 (by decide), user.read (head.1.field 8 8 (by decide)), ?_⟩
  go_put user code h text 208 8 (readLE mem (tx + 8) 8) rfl
  have v2 : readLE _ (tx + 16) 8 = _ := (h.load head 16 8 (by decide)).trans many
  go_step text run [v2]
  refine ⟨user.read (head.1.field 16 8 (by decide)), ?_⟩
  go_put user code h text 56 8 (word numIn) rfl
  go_step text 320 run [known% h 32 8 (word numIn)]
  refine ⟨h.get user 32 8 (by decide), ?_⟩
  go_forget h (header ins outs numIn numOut version time ++ args link tx)
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rows, rfl, rfl, rfl, rfl,
    rfl, h⟩

/-- The first loop ends, and the routine asks for the output records. -/
theorem fourth (h : Kept p H layout sp g depth I start mem
      (header ins outs numIn numOut version time ++ args link tx) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 320) sp g s) (cursor : s.regs 1 = word n)
    (size : s.regs 7 = word n) (txAt : s.regs 2 = tx)
    (head : Source p H ⟨sp, depth, layout.top⟩ mem tx 64)
    (many : readLE mem (tx + 40) 8 = word numOut) :
    CheckedArrives p s fun u => ∃ q,
      Kept p H layout sp g depth I start mem
        ((24, 8, word numOut) :: header ins outs numIn numOut version time ++ args link tx)
        cost q ∧
      Enters btcdAMD64MakeSliceBase (here + 598) sp g q u ∧
      u.regs 0 = btcdAMD64TxOutTypeBase ∧ u.regs 3 = word numOut ∧ u.regs 1 = word numOut := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [cursor, size]
  rw [ite_eq_left (by simp)]
  have v1 : readLE _ (tx + 40) 8 = _ := (h.load head 40 8 (by decide)).trans many
  go_step text run [txAt, v1]
  refine ⟨user.read (head.1.field 40 8 (by decide)), ?_⟩
  go_put user code h text 24 8 (word numOut) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    (by decide : here + 2723008#64 = btcdAMD64TxOutTypeBase), rfl, rfl⟩

/-- The second loop starts. -/
theorem enterOutputs (h : Kept p H layout sp g depth I start mem
      ((24, 8, word numOut) :: header ins outs numIn numOut version time ++ args link tx)
      cost s.mem)
    (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (run : Runs (here + 598) sp g s) (rows : s.regs 0 = row)
    (head : Source p H ⟨sp, depth, layout.top⟩ mem tx 64)
    (many : readLE mem (tx + 40) 8 = word numOut) :
    CheckedArrives p s fun u => Runs (here + 640) sp g u ∧ u.regs 0 = row ∧ u.regs 1 = 0 ∧
      u.regs 2 = word numOut ∧ u.regs 6 = readLE mem (tx + 32) 8 ∧ u.regs 7 = word numOut ∧
      Kept p H layout sp g depth I start mem
        (header ins outs numIn numOut version time ++ args link tx) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have v1 : readLE _ (tx + 32) 8 = _ := h.load head 32 8 (by decide)
  have v2 : readLE _ (tx + 40) 8 = _ := (h.load head 40 8 (by decide)).trans many
  go_step text 640 run [known% h 240 8 tx, v1, v2, known% h 24 8 (word numOut)]
  go_forget h (header ins outs numIn numOut version time ++ args link tx)
  exact ⟨h.get user 240 8 (by decide), user.read (head.1.field 32 8 (by decide)),
    user.read (head.1.field 40 8 (by decide)), h.get user 24 8 (by decide),
    by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rows, rfl, rfl, rfl, rfl, h⟩

/-- Equal bytes give equal words. -/
private theorem read_moved {m heap : Memory} {a b : Word} {size : Nat}
    (same : ∀ i < size, heap (a + word i) = m (b + word i)) (off k : Nat) (fits : off + k ≤ size) :
    readLE heap (a + word off) k = readLE m (b + word off) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have byte := same (off + k) (by omega)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at byte
    rw [readLE, readLE, ih (by omega)]
    exact congrArg (fun x : BitVec 8 => _ ||| (x.zeroExtend 64 <<< (8 * k))) byte

/-- The result area of the copy. -/
abbrev result (ins outs : Word) (numIn numOut : Nat) (version time : BitVec 32) : Fields :=
  [(64, 4, version.zeroExtend 64), (72, 8, ins), (80, 8, word numIn), (88, 8, word numIn),
    (96, 8, outs), (104, 8, word numOut), (112, 8, word numOut), (120, 4, time.zeroExtend 64)]

/-- The second loop ends, and the routine copies the header to its result
area. -/
theorem deliver (h : Kept p H layout sp g depth I start mem
      (header ins outs numIn numOut version time ++ args link tx) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (run : Runs (here + 640) sp g s) (cursor : s.regs 1 = word n) (size : s.regs 2 = word n) :
    CheckedArrives p s fun u => Runs (here + 858) sp g u ∧
      Kept p H layout sp g depth I start mem
        (result ins outs numIn numOut version time ++ args link tx) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine arrives_bind (from_pc run.pc (Execute.cloneOutputDone text ex (cursor.trans size.symm))) ?_
  rintro t ⟨tpc, tregs, -, tmem⟩
  have up (k : Word) : sp - 8 + k = sp + (k - 8) := by bv_decide
  refine arrives_bind (from_pc tpc (Execute.cloneResultStart (sp := sp - 8) (tmem ▸ text) ex
    (by rw [tregs, run.stack, BitVec.sub_add_cancel]))) ?_
  rintro v ⟨vpc, v4, v14, -, v46, v47, v2, v11, vmem⟩
  rw [tregs] at v14 v46 v47
  rw [up] at v2 v11
  have apart : BtcLean.Impl.Btcd.RiscV.DisjointRead (sp + 64) 64 (sp + 128) 64 :=
    .atOffsets sp (by decide)
  refine arrives_mono (from_pc vpc (Execute.cloneResult (vmem ▸ tmem ▸ text) ex apart
    (h.get user 128 64 (by decide)) (h.grant user 64 64 (by decide)) v11 v2)) ?_
  rintro w ⟨wpc, w4, w14, -, w46, w47, wmem⟩
  rw [vmem, tmem] at wmem
  have writes : Changes [(sp + word 64, 64)] s.mem w.mem := by
    rw [wmem]
    exact Changes.framed (Execute.copyFields_span _ _ _ 8 8 le_rfl (by decide))
      (List.mem_singleton_self _)
  have kept := h.wrote (k := 0) (rs := [(64, 64)]) writes (Nat.zero_le _)
    (fun w mem => .inr ⟨_, .head _, by obtain rfl := List.mem_singleton.mp mem; exact .refl _⟩)
    (of_decide_eq_true rfl) (by decide)
  have moved (off k : Nat) (x : Word) (fits : off + k ≤ 64)
      (mem : (128 + off, k, x) ∈ header ins outs numIn numOut version time ++ args link tx) :
      readLE w.mem (sp + word (64 + off)) k = x := by
    have bytes : ∀ i < 64, w.mem (sp + word 64 + word i) = s.mem (sp + word 128 + word i) := by
      intro i hi
      rw [wmem]
      exact Execute.cloneByte (n := 8) (by decide) (by omega)
    have eq := read_moved bytes off k fits
    rw [BitVec.add_assoc, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add] at eq
    exact eq.trans (h.holds _ mem)
  refine ⟨⟨wpc, w4.trans (v4.trans (BitVec.sub_add_cancel _ _)), w14.trans (v14.trans run.thread),
    w46.trans (v46.trans run.low), w47.trans (v47.trans run.high)⟩, { kept with
    holds := fun q mem => ?_
    inside := fun q mem => ?_ }⟩
  · rcases List.mem_append.mp mem with mem | mem
    · simp only [result, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact moved 0 4 _ (by decide) (by field_mem)
      · exact moved 8 8 _ (by decide) (by field_mem)
      · exact moved 16 8 _ (by decide) (by field_mem)
      · exact moved 24 8 _ (by decide) (by field_mem)
      · exact moved 32 8 _ (by decide) (by field_mem)
      · exact moved 40 8 _ (by decide) (by field_mem)
      · exact moved 48 8 _ (by decide) (by field_mem)
      exact moved 56 4 _ (by decide) (by field_mem)
    exact kept.holds q (List.mem_append_right _ mem)
  rcases List.mem_append.mp mem with mem | mem
  · simp only [result, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact of_decide_eq_true rfl
  exact kept.inside q (List.mem_append_right _ mem)

/-- The routine returns the header of the copy. -/
theorem leave (h : Kept p H layout sp g depth I start mem
      (result ins outs numIn numOut version time ++ args link tx) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 858) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 240) g u ∧
      u.regs 0 = version.zeroExtend 64 ∧ u.regs 3 = ins ∧ u.regs 1 = word numIn ∧
      u.regs 7 = word numIn ∧ u.regs 6 = outs ∧ u.regs 8 = word numOut ∧
      u.regs 9 = word numOut ∧ u.regs 10 = time.zeroExtend 64 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 232#64) 8 = link := h.holds (232, 8, link) (by field_mem)
  go_step text run [known% h 64 4 (version.zeroExtend 64), known% h 72 8 ins,
    known% h 80 8 (word numIn), known% h 88 8 (word numIn), known% h 96 8 outs,
    known% h 104 8 (word numOut), known% h 112 8 (word numOut),
    known% h 120 4 (time.zeroExtend 64), link', low_half]
  exact ⟨h.get user 64 4 (by decide), h.get user 72 8 (by decide), h.get user 80 8 (by decide),
    h.get user 88 8 (by decide), h.get user 96 8 (by decide), h.get user 104 8 (by decide),
    h.get user 112 8 (by decide), h.get user 120 4 (by decide), h.get user 224 8 (by decide),
    h.get user 232 8 (by decide), canonical, ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    by simp⟩

end BtcLean.Impl.ISA.X86.Clone
