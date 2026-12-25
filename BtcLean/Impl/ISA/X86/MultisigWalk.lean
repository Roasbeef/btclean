import BtcLean.Impl.ISA.X86.MultisigHead
import BtcLean.Impl.ISA.X86.MultisigRemove

/-!
  # The start and the ways back of the walk in btcd's opcodeCheckMultiSig

  Checked claims:
  * After the removal of the signatures the x86-64 code reaches the head of the
    walk with no key and no signature used.
  * Every way back to the head of the walk loads the same registers.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {sp g : Word}
  {depth : Nat} {c : Call} {i j cost : Nat} {flags : Script.Flags} {start first : Memory}
  {s : State} {w : Nat → Word} {t : Taken} {rec ptr kptr klen kcap : Word}
  {len cap : Nat} {l : Segwit.Fields}

/-- The opcode saves the slice of the script code and loads the counters. -/
theorem startWalk (h : Kept p H layout sp g depth I start first
      (poppedWords c t.keys t.sigs ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 1976) sp g s) (t0 : s.regs 0 = c.vm) (t1 : s.regs 1 = word c.sigs.length)
    (t2 : s.regs 2 = t.src) (t10 : s.regs 10 = word t.code.length) (t9 : s.regs 9 = word t.cap) :
    CheckedArrives p s fun u => (Runs (here + 2252) sp g u ∧ Walking c t 0 0 u.regs) ∧
      Kept p H layout sp g depth I start first (walkWords c t ++ buffers w) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 112 8 (word c.sigs.length), t1]
  refine ⟨h.get user 112 8 (by decide), ?_⟩
  rw [ite_eq_left (by simp)]
  go_step text run [t2]
  go_put user code h text 304 8 t.src rfl
  go_step text run [t10]
  go_put user code h text 144 8 (word t.code.length) rfl
  go_step text run [t9]
  go_put user code h text 152 8 (word t.cap) rfl
  go_step text 2252 run [known% h 216 8 (word c.keys.length), known% h 280 8 t.sigs,
    known% h 168 8 (word c.keys.length), known% h 320 8 t.keys,
    known% h 208 8 (word c.sigs.length)]
  go_forget h (walkWords c t ++ buffers w)
  exact ⟨h.get user 216 8 (by decide), h.get user 280 8 (by decide), h.get user 168 8 (by decide),
    h.get user 320 8 (by decide), h.get user 208 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
      ⟨⟨rfl, word_succ _, rfl, rfl, rfl, rfl, rfl⟩, t0, ⟨t2, t10, t9⟩, rfl⟩⟩, h⟩

/-- The way back to the head of the walk. -/
theorem backWalk (h : Kept p H layout sp g depth I start first (walkWords c t) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 2217) sp g s) (regs : Counters c t i (c.keys.length - j) s.regs)
    (used : s.regs 7 = word j) (lt : j < c.keys.length) :
    CheckedArrives p s fun u => (Runs (here + 2252) sp g u ∧ Walking c t i (j + 1) u.regs) ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 2252 run [known% h 632 8 c.vm, known% h 304 8 t.src, known% h 152 8 (word t.cap),
    known% h 144 8 (word t.code.length), used]
  refine ⟨h.get user 632 8 (by decide), h.get user 304 8 (by decide), h.get user 152 8 (by decide),
    h.get user 144 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, ⟨⟨regs.left, ?_, regs.index, regs.count,
      regs.sigs, regs.total, regs.keys⟩, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩, rfl⟩
  · rw [show c.keys.length - (j + 1) + 1 = c.keys.length - j by omega]
    exact regs.more
  change word j = word (j + 1) - 1
  rw [← word_succ, BitVec.add_sub_cancel]

/-- The walk takes the next key and the record of the next signature. -/
theorem stepWalk (h : Kept p H layout sp g depth I start first (walkWords c t ++ buffers w) cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 2252) sp g s) (regs : Walking c t i j s.regs) (one : i < c.sigs.length)
    (two : j < c.keys.length) (enough : c.sigs.length - i ≤ c.keys.length - j)
    (few : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length)
    (cell : UserSpan p.readable (t.sigs + word (8 * i)) 8 ∧
      readLE s.mem (t.sigs + word (8 * i)) 8 = rec) :
    CheckedArrives p s fun u => (Runs (here + 2345) sp g u ∧
        Counters c t i (c.keys.length - j) u.regs ∧ u.regs 7 = word j ∧ u.regs 6 = word j - 1 ∧
        u.regs 2 = rec) ∧
      Kept p H layout sp g depth I start first (passWords c t i j ++ buffers w) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  obtain ⟨⟨r1, r8, r3, r11, r12, r13, r15⟩, r0, ⟨r2, r10, r9⟩, r6⟩ := regs
  have int {i : Nat} (small : i < 2 ^ 63) : (word i).toInt = i := word_signed small
  have pred : word (c.keys.length - j + 1) - 1 = word (c.keys.length - j) := by
    rw [← word_succ, BitVec.add_sub_cancel]
  refine from_pc run.pc ?_
  go_step text run [r1]
  rw [ite_eq_right (by rw [int (by omega)]; simpa using (show c.sigs.length - i ≠ 0 by omega))]
  go_step text run [r8, r1, pred]
  rw [ite_eq_right (by
    rw [int (by omega), int (by omega)]
    simpa using (show ¬c.keys.length - j < c.sigs.length - i by omega))]
  go_step text run [r3, r11]
  rw [ite_eq_right (below_words one (by omega))]
  go_step text run [r12, r3, scaled i, r6, r13, BitVec.sub_add_cancel, cell.2]
  refine ⟨cell.1, ?_⟩
  rw [ite_eq_right (above_words two (by omega))]
  go_step text run [r1]
  go_put user code h text 208 8 (word (c.sigs.length - i)) rfl
  go_step text run [r6, BitVec.sub_add_cancel]
  go_put user code h text 184 8 (word j) rfl
  go_step text run []
  go_put user code h text 216 8 (word (c.keys.length - j)) rfl
  go_step text run [r3]
  go_put user code h text 128 8 (word i) rfl
  go_forget h (passWords c t i j ++ buffers w)
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
      ⟨r1, rfl, r3, r11, r12, r13, r15⟩, rfl, r6, rfl⟩, h⟩

/-- The offset of a row in the way the code computes it from the row before. -/
theorem scaled_row {x : Word} (before : x = word j - 1) (k : Word) :
    (x + x <<< 1) <<< 3 + (24 + k) = word (24 * j) + k := by
  rw [before, word, word, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 j = x
  bv_decide

/-- The walk loads the two slices and tests the length of the signature. -/
theorem loadPair (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (run : Runs (here + 2345) sp g s) (r2 : s.regs 2 = rec) (r6 : s.regs 6 = word j - 1)
    (r15 : s.regs 15 = t.keys) (read : UserSpan p.readable rec 24)
    (sig : SliceAt s.mem rec ptr (word len) (word cap)) (small : len < 2 ^ 63)
    (row : UserSpan p.readable (t.keys + word (24 * j)) 24)
    (key : SliceAt s.mem (t.keys + word (24 * j)) kptr klen kcap) :
    CheckedArrives p s fun u => Runs (if len = 0 then here + 3518 else here + 2377) sp g u ∧
      (∀ k ∈ [1, 2, 3, 7, 8, 11, 12, 13, 15], u.regs k = s.regs k) ∧ u.regs 9 = word len ∧
      (u.regs 10 = kptr ∧ u.regs 0 = klen ∧ u.regs 6 = kcap) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  obtain ⟨one, two, three⟩ := sig
  obtain ⟨four, five, six⟩ := key
  have r24 : (s.regs 6 + s.regs 6 <<< 1) <<< 3 + 24 = word (24 * j) :=
    (scaled_row r6 0).trans (BitVec.add_zero _)
  have r32 : (s.regs 6 + s.regs 6 <<< 1) <<< 3 + 32 = word (24 * j) + 8 := scaled_row r6 8
  have r40 : (s.regs 6 + s.regs 6 <<< 1) <<< 3 + 40 = word (24 * j) + 16 := scaled_row r6 16
  have cell (k : Nat) (fits : k + 8 ≤ 24) :
      UserSpan p.readable (t.keys + (word (24 * j) + BitVec.ofNat 64 k)) 8 :=
    BitVec.add_assoc _ _ _ ▸ row.field k 8 fits
  rw [show t.keys + word (24 * j) + 0 = t.keys + word (24 * j) from BitVec.add_zero _] at four
  rw [BitVec.add_assoc] at five six
  go_step text run [r2, r15, r24, r32, r40, two, five, six]
  refine ⟨read.field 8 8 (by decide), by simpa using cell 0 (by decide), cell 8 (by decide),
    cell 16 (by decide), ?_⟩
  simp only [word_zero small, decide_eq_true_eq]
  refine ⟨?_, _, .refl, ⟨?_, run.stack, run.thread, run.low, run.high⟩, fun k mem => ?_, rfl,
    ⟨four, rfl, rfl⟩, rfl⟩
  · split <;> (dsimp only; decide)
  · split <;> (dsimp only; decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- After the removal of the signatures the opcode reaches the head of the
walk. -/
theorem Removing.next {keys sigs : Word} {recs : List Word} {code : List UInt8}
    (at_ : Removing p H I sp depth c flags start first keys sigs recs cost c.sigs.length code s)
    (linked : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p) :
    CheckedArrives p s fun u => ∃ src cap,
      Head p H I sp depth c flags start first ⟨keys, sigs, recs, src, cap, code⟩ cost 0 0 u := by
  obtain ⟨run, ⟨t0, t1⟩, ⟨src, cap, t2, t10, t9, coded⟩, paused, tables, young⟩ := at_
  have walked : Walked p H I sp depth c flags start first ⟨keys, sigs, recs, src, cap, code⟩ cost
      (poppedWords c keys sigs) s.mem := ⟨paused, tables, coded, young⟩
  refine arrives_mono (startWalk (t := ⟨keys, sigs, recs, src, cap, code⟩) paused.begin linked user
    run t0 t1 t2 t10 t9) fun u ⟨⟨run, regs⟩, k⟩ => ⟨src, cap, run, regs, walked.finish k,
      Nat.zero_le _, Nat.zero_le _⟩

/-- The way back to the head of the walk after a pass. -/
theorem Walked.back (h : Walked p H I sp depth c flags start first t cost l s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (sub : ∀ q ∈ walkWords c t, q ∈ l) (run : Runs (here + 2217) sp c.thread s)
    (regs : Counters c t i (c.keys.length - j) s.regs) (used : s.regs 7 = word j)
    (few : i ≤ c.sigs.length) (lt : j < c.keys.length) :
    CheckedArrives p s (Head p H I sp depth c flags start first t cost i (j + 1)) := by
  have h := h.forget sub
  refine arrives_mono (backWalk h.paused.stage.kept code user run regs used lt)
    fun u ⟨⟨run, regs⟩, same⟩ => ⟨run, regs, same ▸ h, few, lt⟩

end BtcLean.Impl.ISA.X86.Multisig
