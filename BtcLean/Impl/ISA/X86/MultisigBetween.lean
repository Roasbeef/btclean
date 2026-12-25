import BtcLean.Impl.ISA.MultisigFinalCode
import BtcLean.Impl.ISA.X86.MultisigFiling
import BtcLean.Impl.ISA.X86.MultisigTakeKeys

/-!
  # Between the first two loops of btcd's opcodeCheckMultiSig on x86-64

  Checked claims:
  * After the last key the opcode takes the number of signatures off the main
    stack and prepares an empty table for them.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Item count_word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Script.ScriptNum (decode)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {sp g vm link keys : Word} {depth : Nat} {c : Call} {cur : Cursor}
  {index i n k cost fee hashFee checkFee : Nat} {flags : Script.Flags} {script : List UInt8}
  {start first : Memory} {s : State} {w : Nat → Word}

/-- The words of the frame after the last key. -/
abbrev countWords (vm link keys : Word) (n : Nat) : Segwit.Fields :=
  [(168, 8, word n), (320, 8, keys), (216, 8, word n), (336, 8, vm + 288), (632, 8, vm),
    (592, 8, link)]

/-- The opcode compares the number of signatures with the number of keys. -/
theorem countSigs (h : Kept p H layout sp g depth I start first
      (countWords vm link keys n ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 965) sp g s) (t0 : s.regs 0 = word k) (t3 : s.regs 3 = 0)
    (le : k ≤ n) (few : n ≤ 20) :
    CheckedArrives p s fun u => (Runs (here + 1038) sp g u ∧ u.regs 1 = word k ∧
        u.regs 2 = word n) ∧ Kept p H layout sp g depth I start first
          ((208, 8, word k) :: countWords vm link keys n ++ buffers w) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have int {i : Nat} (small : i < 2 ^ 63) : (word i).toInt = i := word_signed small
  have k_int := int (i := k) (by omega)
  have cut : ((word k).truncate 32).signExtend 64 = word k := sign_word (by omega)
  refine from_pc run.pc ?_
  go_step text run [t0, t3]
  rw [ite_eq_right (by decide)]
  go_step text run [t0, t3]
  rw [ite_eq_left (by
    rw [k_int]
    exact decide_eq_true (by change (k : Int) ≤ 2147483647; omega))]
  go_step text run [t0, t3]
  rw [ite_eq_left (by
    rw [k_int]
    exact decide_eq_true (by change (-2147483648 : Int) ≤ k; omega))]
  go_step text run [t0, cut]
  rw [ite_eq_right (by rw [k_int]; simp)]
  go_step text run [known% h 216 8 (word n)]
  refine ⟨h.get user 216 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [k_int, int (i := n) (by omega)]
    simpa using (show ¬(n : Int) < k by omega))]
  go_step text run []
  go_put user code h text 208 8 (word k) rfl
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    rfl, rfl⟩, h⟩

/-- The known words while the table of the signatures is in the frame. -/
abbrev hereWords (w : Nat → Word) (vm link keys : Word) (n k : Nat) : Segwit.Fields :=
  (208, 8, word k) :: countWords vm link keys n ++
    [(536, 8, w 4), (544, 8, w 5), (552, 8, w 6)]

/-- Up to four signatures fit the buffer in the frame. -/
theorem sigsHere (h : Kept p H layout sp g depth I start first
      ((208, 8, word k) :: countWords vm link keys n ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 1038) sp g s) (t1 : s.regs 1 = word k) (t2 : s.regs 2 = word n)
    (few : k ≤ 4) :
    CheckedArrives p s fun u => (Runs (here + 1330) sp g u ∧
        FilingRegs (sp + word 504) n k 0 u.regs) ∧ Kept p H layout sp g depth I start first
          (hereWords w vm link keys n k) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [t1]
  erw [ite_eq_right (not_above_words (b := 4) few (by decide))]
  go_forget h (hereWords w vm link keys n k)
  go_wipe user code h text run 504 512 []
  go_wipe user code h text run 520 528 []
  go_step text run [t1, t2]
  go_step text 1330 run [t1, t2]
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, rfl, rfl, rfl, t1, t2⟩⟩, h⟩

/-- For more signatures the opcode asks the runtime for a table. -/
theorem sigsAsk (h : Kept p H layout sp g depth I start first
      ((208, 8, word k) :: countWords vm link keys n ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 1038) sp g s) (t1 : s.regs 1 = word k)
    (many : 4 < k) (small : k < 2 ^ 63) :
    CheckedArrives p s fun u => Enters btcdAMD64MakeSliceBase (here + 1085) sp g s.mem u ∧
      u.regs 0 = GoElement.parsedPointer.base ∧ u.regs 3 = 0 ∧ u.regs 1 = word k := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [t1]
  rw [ite_eq_left (by simpa using above_words (b := 4) many small)]
  go_step text run [t1]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2225920#64 = GoElement.parsedPointer.base by decide, rfl, t1⟩

/-- The runtime has returned the table. -/
theorem sigsMade (h : Kept p H layout sp g depth I start first
      ((208, 8, word k) :: countWords vm link keys n ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 1085) sp g s) :
    CheckedArrives p s fun u => (Runs (here + 1330) sp g u ∧
      FilingRegs (s.regs 0) n k 0 u.regs) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1330 run [known% h 208 8 (word k), known% h 216 8 (word n)]
  exact ⟨h.get user 208 8 (by decide), h.get user 216 8 (by decide), by dsimp only; decide, _,
    .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, rfl⟩

/-- Two ranges next to each other. -/
private theorem both {a b : Word} {n : Nat} (low : DisjointRead a n b 504)
    (high : DisjointRead a n (b + word 504) 32) : DisjointRead (b + word 0) 536 a n := by
  have all : DisjointRead a n b 536 := fun i hi => by
    rcases Nat.lt_or_ge i 504 with lt | ge
    · exact low i lt
    have := high (i - 504) (by omega)
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' ge] at this
  simpa [word] using all.flip

/-- From the end of the first loop to the start of the second loop. -/
theorem Taking.next (at_ : Taking p H I sp depth c start first keys cost c.keys.length s)
    (env : Env p I c cur index flags script start)
    (needs : Needs p lib H depth fee hashFee checkFee I start)
    (need : decode c.need.bytes = c.sigs.length ∧ c.need.bytes.length ≤ 4)
    (apart : DisjointRead keys (24 * c.keys.length) (sp + word 504) 32)
    (room : cost + H.charge (8 * c.sigs.length) ≤ H.room first) :
    Served p lib (fun t => ∃ sigs, Filing p H I sp depth c flags start first keys sigs
      (cost + H.charge (8 * c.sigs.length)) [] t) s := by
  obtain ⟨run, regs, paused, block, placed, taken, -⟩ := at_
  have limit := env.counts
  -- The loop is over.
  refine .block (countAsk paused.begin needs.code needs.user needs.deep run regs)
    fun t ⟨m, k, enters, t0⟩ => ?_
  have ⟨h, e⟩ := paused.finish k
  have rows := taken.spent e block.own.safe le_rfl (block_far block paused.lower far_frame)
  have b := block.spent e
  rw [show c.below + (c.sigs.length + 2 + (c.keys.length - c.keys.length)) =
    c.below + (c.sigs.length + 1) + 1 by omega] at h
  -- PopInt returns the number of signatures.
  refine .block (h.number env needs enters (of_decide_eq_true rfl) t0 c.item_need need.2
    (of_decide_eq_true rfl)) fun u ⟨⟨run, u0, u3⟩, h2, e2⟩ => ?_
  rw [count_word need.1] at u0
  have rows := rows.spent e2 b.own.safe le_rfl (block_far b h.lower (far_pop (by decide)))
  have b := b.spent e2
  -- The opcode compares it with the number of keys.
  refine .block (countSigs h2.begin needs.code needs.user run u0 u3 limit.2 limit.1)
    fun v ⟨⟨run, v1, v2⟩, k⟩ => ?_
  have used := h2.grown.room
  have low := b.below h2.lower
  by_cases few : c.sigs.length ≤ 4
  · refine .block (sigsHere k needs.code needs.user run v1 v2 few) fun x ⟨⟨run, regs⟩, k⟩ => ?_
    have h3 := (h2.turn (k.forget fun q mem => List.mem_append_left _ mem)).weaken
      (more := cost + H.charge (8 * c.sigs.length)) (by omega)
    have e3 : GoSpent H sp [(sp + word 0, 536), (sp + word 560, 80)] 0 u.mem x.mem :=
      kept_spent (i := 4) k (fun j le lt => List.mem_append_right _ (by
        interval_cases j <;> simp)) (by decide)
    refine .done ⟨sp + word 504, run, regs, ?_, ?_, .inr ⟨504, rfl, by omega⟩, by simp⟩
    · simpa [Nat.add_comm 1] using h3
    refine ⟨b.spent e3, h3.buffer env (by decide) (by omega) rfl, ?_,
      rows.spent e3 b.own.safe le_rfl ?_, by simp, by simp, by simp, .nil, by simp, by simp,
      by simp⟩
    · simpa using apart.field 0 (8 * c.sigs.length) (by omega)
    exact fun r mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact both low apart
      obtain rfl := List.mem_singleton.mp mem
      exact b.high.flip
  refine .block (sigsAsk k needs.code needs.user needs.deep run v1 (by omega) (by omega))
    fun x ⟨enters, x0, x3, x1⟩ => ?_
  obtain ⟨d, fits, slices⟩ := needs.slices
  refine k.slice (k := .parsedPointer) slices enters needs.make fits (of_decide_eq_true rfl)
    (needs.rows _ (.tail _ (.head _))) x0 (len := 0) x3 x1 (Nat.zero_le _) (by omega)
    (by change 0 + H.charge (8 * c.sigs.length) ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun y run k own fresh => ?_
  have ⟨h3, e3⟩ := h2.finish k
  have young := fresh.before h2.grown
  refine .block (sigsMade k needs.code needs.user run) fun z ⟨⟨run, regs⟩, same⟩ => ?_
  refine .done ⟨y.regs 0, run, regs, ?_, ?_, .inl young.free, by simp⟩
  · rw [same, show c.below + (1 + (c.sigs.length - ([] : List Word).length)) =
        c.below + (c.sigs.length + 1) by simp [Nat.add_comm 1],
      show cost + H.charge (8 * c.sigs.length) + ([] : List Word).length * H.charge 32 =
        cost + (0 + H.charge (8 * c.sigs.length)) by simp]
    exact h3
  rw [same]
  exact ⟨b.spent e3, h2.fresh env fresh (by omega),
    GoHeap.free_apart fresh.free (b.own.safe.mono fun _ safe => safe.live) |>.flip,
    rows.spent e3 b.own.safe le_rfl (block_far b h2.lower far_frame), by simp, by simp, by simp,
    .nil, by simp, by simp, by simp⟩

end BtcLean.Impl.ISA.X86.Multisig
