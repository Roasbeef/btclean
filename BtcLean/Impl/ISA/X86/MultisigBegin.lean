import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.MultisigPops

/-!
  # btcd's opcodeCheckMultiSig opens its frame on x86-64

  Checked claims:
  * The opcode saves the engine and asks for the number of keys.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {sp g vm link pc fs : Word} {depth index n d ops cost off k : Nat} {c : Call} {cur : Cursor}
  {l : Fields}
  {flags : Script.Flags} {script : List UInt8} {start first m : Memory} {s : State}
  {a : StackArea} {r : Nat → Word} {f : Flags} {post : State → Prop}

/-- An unchanged word of the engine. -/
theorem Env.load (env : Env p I c cur index flags script start) (user : Canonical p)
    (f : GoFrame p H a c.thread I start m)
    (part : off + k ≤ 296 ∨ 304 ≤ off ∧ off + k ≤ 376 ∨ 384 ≤ off ∧ off + k ≤ 440) :
    UserSpan p.readable (c.vm + BitVec.ofNat 64 off) k ∧
      readLE m (c.vm + BitVec.ofNat 64 off) k = readLE start (c.vm + BitVec.ofNat 64 off) k := by
  refine ⟨user.read (env.engine.field off k (by omega)), f.read ?_⟩
  have shift {b : Nat} (le : b ≤ off) :
      c.vm + BitVec.ofNat 64 b + BitVec.ofNat 64 (off - b) = c.vm + BitVec.ofNat 64 off := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' le]
  rcases part with low | ⟨low, high⟩ | ⟨low, high⟩
  · exact env.fixed.1.field off k low
  · exact shift low ▸ env.fixed.2.1.field (off - 304) k (by omega)
  exact shift low ▸ env.fixed.2.2.field (off - 384) k (by omega)

/-- The opcode opens its frame and asks for the number of keys. -/
theorem begin (h : Kept p H layout sp c.thread depth I start first [(592, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (env : Env p I c cur index flags script start) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 592) c.thread s) (at_ : s.regs 6 = c.vm) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp c.thread depth I start first
        [(336, 8, c.vm + 288), (632, 8, c.vm), (592, 8, link)] 0 m ∧
      Enters btcdAMD64StackPopIntBase (here + 71) sp c.thread m u ∧ u.regs 0 = c.vm + 288 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code h text run 592 584 464 [(592, 8, link)]
  have tap := env.load user h.frame (off := 424) (k := 8) (by decide)
  simp only [at_, show readLE _ (c.vm + 424) 8 = 0 from tap.2.trans env.legacy.2]
  refine ⟨tap.1, ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [at_]
  go_put user code h text 632 8 c.vm rfl
  go_step text run [at_]
  go_put user code h text 336 8 (c.vm + 288) rfl
  go_step text run [at_]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The opcode counts the keys as operations. -/
theorem Paused.counted (user : Canonical p) (h : Paused p H I sp depth c start first d ops cost l m)
    (text : Linked p I start (here, btcdAMD64OpCheckMultiSig)) {next : Nat}
    (run : ∀ q, Paused p H I sp depth c start first d next cost l q →
      Mapped here btcdAMD64OpCheckMultiSig q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (c.vm + 376) 8 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 m (c.vm + 376) (word next), fs⟩ post := by
  refine h.stage.store user text (h.lent _ (.tail _ (.head _))) (.tail _ (.head _)) 0 8
    (BitVec.add_zero _).symm le_rfl fun q eq b e text => run q ⟨b, fun r mem =>
      (h.lent r mem).after e.grown, (e.read (h.lent _ (.head _)).safe (.single ?_)).trans h.items,
      eq ▸ Scan.read_eight _ _ _⟩ text
  exact Segwit.gap_disjoint (sp := c.vm) (b := 376) (k := 8) (c := 296) (n := 8) (by decide)
    (by decide) (by decide)

/-- The opcode tests the number of keys and counts them as operations. -/
theorem Paused.countKeys (h : Paused p H I sp depth c start first d ops cost
      [(336, 8, c.vm + 288), (632, 8, c.vm), (592, 8, link)] s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 71) sp c.thread s) (t0 : s.regs 0 = word n) (t3 : s.regs 3 = 0)
    (few : n ≤ 20) (total : ops + n ≤ 201) :
    CheckedArrives p s fun u => Runs (here + 172) sp c.thread u ∧ u.regs 1 = word n ∧
      u.regs 2 = c.vm ∧ Paused p H I sp depth c start first d (ops + n) cost
        [(336, 8, c.vm + 288), (632, 8, c.vm), (592, 8, link)] u.mem := by
  have ex := code.1
  have k := h.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have int {i : Nat} (small : i < 2 ^ 63) : (word i).toInt = i := word_signed small
  have n_int := int (i := n) (by omega)
  have cut : ((word n).truncate 32).signExtend 64 = word n := sign_word (by omega)
  have sum : word ops + word n = word (ops + n) := by rw [word, word, word, BitVec.ofNat_add]
  refine from_pc run.pc ?_
  go_step text run [t0, t3]
  rw [ite_eq_right (by decide)]
  go_step text run [t0, t3]
  rw [ite_eq_left (by
    rw [n_int]
    exact decide_eq_true (by change (n : Int) ≤ 2147483647; omega))]
  go_step text run [t0, t3]
  rw [ite_eq_left (by
    rw [n_int]
    exact decide_eq_true (by change (-2147483648 : Int) ≤ n; omega))]
  go_step text run [t0, cut]
  rw [ite_eq_right (by rw [n_int]; simp)]
  go_step text run []
  rw [ite_eq_right (by
    rw [n_int]
    simpa using (show ¬(20 : Int) < n by omega))]
  go_step text run [known% k 632 8 c.vm, h.count, sum]
  refine ⟨k.get user 632 8 (by decide), user.read (h.lent _ (.tail _ (.head _))).read, ?_⟩
  refine h.counted user code (next := ops + n) fun q h text => ?_
  go_step text 172 run []
  rw [ite_eq_right (by
    rw [int (by omega)]
    simpa using (show ¬(201 : Int) < (ops + n : Nat) by omega))]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl,
    h⟩

/-- The registers at the head of the first loop after `i` keys. The table at
`table` has a row for each of the `n` keys. -/
def TakingRegs (vm table : Word) (n i : Nat) (r : Nat → Word) : Prop :=
  r 0 = table ∧ r 3 = word n ∧ r 1 = word n ∧ r 2 = vm ∧ r 6 = word i ∧ r 8 = word i

/-- Up to one key fits the buffer in the frame. -/
theorem keysHere (h : Kept p H layout sp g depth I start first
      [(336, 8, vm + 288), (632, 8, vm), (592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 172) sp g s) (t1 : s.regs 1 = word n) (t2 : s.regs 2 = vm)
    (few : n ≤ 1) :
    CheckedArrives p s fun u => Runs (here + 644) sp g u ∧
      TakingRegs vm (sp + word 536) n 0 u.regs ∧ Kept p H layout sp g depth I start first
        [(216, 8, word n), (336, 8, vm + 288), (632, 8, vm), (592, 8, link)] cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [t1]
  go_put user code h text 216 8 (word n) rfl
  go_step text run [t1]
  erw [ite_eq_right (not_above_words (b := 1) few (by decide))]
  go_step text run []
  go_spill user code h text 536 8
  go_wipe user code h text run 544 552 []
  go_step text run [t1, t2]
  go_step text 644 run [t1, t2]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, rfl, t1, t2, rfl, rfl⟩, h⟩

/-- For more keys the opcode asks the runtime for a table. -/
theorem keysAsk (h : Kept p H layout sp g depth I start first
      [(336, 8, vm + 288), (632, 8, vm), (592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 172) sp g s) (t1 : s.regs 1 = word n) (many : 1 < n)
    (small : n < 2 ^ 63) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        [(216, 8, word n), (336, 8, vm + 288), (632, 8, vm), (592, 8, link)] cost m ∧
      Enters btcdAMD64MakeSliceBase (here + 231) sp g m u ∧ u.regs 0 = GoElement.slice.base ∧
      u.regs 3 = 0 ∧ u.regs 1 = word n := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [t1]
  go_put user code h text 216 8 (word n) rfl
  go_step text run [t1]
  rw [ite_eq_left (by simpa using above_words (b := 1) many small)]
  go_step text run [t1]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2278336#64 = GoElement.slice.base by decide, rfl, t1⟩

/-- The runtime has returned the table. -/
theorem keysMade (h : Kept p H layout sp g depth I start first
      [(216, 8, word n), (336, 8, vm + 288), (632, 8, vm), (592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 231) sp g s) :
    CheckedArrives p s fun u => Runs (here + 644) sp g u ∧
      TakingRegs vm (s.regs 0) n 0 u.regs ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 644 run [known% h 216 8 (word n), known% h 632 8 vm]
  exact ⟨h.get user 216 8 (by decide), h.get user 632 8 (by decide), by dsimp only; decide, _,
    .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Multisig
