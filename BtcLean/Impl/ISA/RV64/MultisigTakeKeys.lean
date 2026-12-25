import BtcLean.Impl.ISA.RV64.MultisigKeys
import BtcLean.Impl.ISA.RV64.MultisigPops
import BtcLean.Impl.ISA.RV64.MultisigTaking

/-!
  # The keys of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * One pass of the first loop takes one key off the main stack and puts it
    into the next row of the table.
  * The loop ends with all keys in the table.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Operand Seen key_item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop} {sp table : Word}
  {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e cost room d i n k : Nat}
  {flags : Script.Flags} {script : List UInt8} {start m heap : Memory} {s : State}
  {items : List Item} {rs : List (Word × Nat)}

/-- One pass of the loop. -/
theorem Taking.pass (at_ : Taking p H I sp depth c start table room cost (d + 1) i s)
    (env : Base p I c start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (lt : i < c.keys.length)
    (order : c.keys.reverse[i]? = some x) (place : Operand p I c.main start d x) :
    CheckedArrives p s (Taking p H I sp depth c start table room cost d (i + 1)) := by
  obtain ⟨pc, ⟨stack, thread⟩, ⟨r6, r8, r9⟩, ⟨r10, r12⟩, paused, block, taken, ⟨-, enough, few⟩⟩ :=
    at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread r6 r8 r9 r10 r12 paused block taken
  subst pc
  have limit := frame.counts
  -- The opcode asks for the next key.
  obtain ⟨⟨_, r1, m1⟩, path1, pc1, link1, sp1, g1, t10, t11, mem1⟩ :=
    askKey (r := r) (env.seat paused.frame frame) stack r8 r6
      (by rw [word_int (by omega), word_int (by omega)]; omega) (paused.words.get rfl)
  dsimp only at pc1 link1 sp1 g1 t10 t11 mem1
  subst pc1
  rw [r9, r10, r12] at mem1
  obtain ⟨paused1, spent1⟩ := paused.puts (n := 520)
    (q := (184, word i) :: (328, table) :: (248, word i) :: (192, word room) :: fixedWords c)
    frame mem1 rfl (by decide) rfl
  have block1 := block.spent spent1
  have taken1 := taken.spent spent1 block.own.safe (by omega) (block.clear_frame paused.lower)
  -- nipN returns it.
  obtain ⟨⟨_, r2, m2⟩, path2, pc2, sp2, g2, ptr2, len2, cap2, nil2, spent2, depth2⟩ :=
    env.nip (s := ⟨_, r1, m1⟩) paused1.frame frame place
      paused1.items rfl link1 (by decide) sp1
      (g1.trans thread) t10 t11
  dsimp only at pc2 sp2 g2 ptr2 len2 cap2 nil2 spent2 depth2
  subst pc2
  have paused2 := paused1.pop (n := 0) env frame (spent2.wider (by simp) le_rfl) rfl (by decide)
    depth2
  have block2 := block1.spent spent2
  have taken2 := taken1.spent spent2 block1.own.safe (by omega)
    (block1.clear_engine (off := 296) (by decide))
  -- The table has room for it.
  obtain ⟨⟨_, r3, m3⟩, path3, pc3, sp3, g3, t35, t36, t37, t310, t311, t312, mem3⟩ :=
    fitKey (r := r2) (env.seat paused2.frame frame) sp2 nil2 (paused2.words.get (off := 184) rfl)
      (paused2.words.get (off := 192) rfl) (paused2.words.get (off := 328) rfl)
      (by rw [word_succ, word_nat (by omega), word_nat (by omega)]; omega)
  dsimp only at pc3 sp3 g3 t35 t36 t37 t310 t311 t312 mem3
  subst pc3 mem3
  -- The opcode stores the length and the capacity of the slice.
  have row : 24 * r3 5 + (-24 + r3 6) = table + word (24 * i) := by
    rw [t35, t36, word, word, BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 i = w
    bv_decide
  have span : 24 * i + 24 ≤ 24 * room := by omega
  have write := block2.own.write.field (24 * i) 24 span
  have barrier := env.barrier
  have far : DisjointRead (table + word (24 * i)) 24 btcdRV64Barrier 4 :=
    DisjointRead.storeField (fun j hj => block2.own.apart _ (barrier.1.2 j hj).2) (24 * i) 24 span
  obtain ⟨⟨_, r4, m4⟩, path4, pc4, sp4, g4, t45, t46, t47, -, t49, t410, mem4⟩ :=
    keepKey (r := r3) (env.seat paused2.frame frame) sp3 row write
      (by
        have := block2.align
        have := write.1
        rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)
      ⟨by decide, barrier.1.mono fun _ h => h.1⟩
      ((paused2.frame.read (barrier.1.mono fun _ h => h.2)).trans barrier.2) far
  dsimp only at pc4 sp4 g4 t45 t46 t47 t49 t410 mem4
  subst pc4
  have inner4 : Changes [(table + word (24 * i), 24)] m3 m4 := by
    have := Segwit.puts_changes (m := m3) (sp := table + word (24 * i)) (parts := [(0, 24)])
      (l := [(8, 8, r3 11), (16, 8, r3 12)]) rfl
    rw [← mem4] at this
    simpa [word] using this
  obtain ⟨paused4, -⟩ := paused2.stored block2 (Segwit.changes_inner inner4 span) rfl
  -- The opcode stores the pointer and advances.
  have align : (table + word (24 * i)).toNat % 8 = 0 := by
    have := block2.align
    have := write.1
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have low := (block2.below paused2.lower).storeField (24 * i) 24 span
  have high : DisjointRead (table + word (24 * i)) 24 (sp + 640) 8 := by
    have far := (block2.high.storeField (24 * i) 24 span).field 64 8 (by decide)
    rw [BitVec.add_assoc] at far
    exact far
  obtain ⟨⟨_, r5, m5⟩, path5, pc5, sp5, g5, t55, t56, t58, t59, t510, t512, mem5⟩ :=
    nextKey (r := r4) (env.seat paused4.frame frame) sp4 (paused4.words.get (off := 640) rfl)
      (paused4.words.get (off := 232) rfl) (paused4.words.get (off := 248) rfl)
      (by rw [t49]; exact ⟨align, by simpa using write.field 0 8 (by decide)⟩)
      (by rw [t49]; simpa using low.storeField 0 8 (by decide))
      (by rw [t49]; simpa using high.storeField 0 8 (by decide))
  dsimp only at pc5 sp5 g5 t55 t56 t58 t59 t510 t512 mem5
  subst pc5
  rw [t49] at mem5
  have inner5 : Changes [(table + word (24 * i), 24)] m3 m5 := by
    refine inner4.trans ?_
    rw [mem5]
    exact Changes.store (off := 0) (width := 8) (.head _) (by decide) (by simp) _ _
  obtain ⟨paused5, spent5⟩ := paused2.stored block2 (Segwit.changes_inner inner5 span) rfl
  refine ⟨_, (((path1.trans path2).trans path3).trans path4).trans path5, rfl,
    ⟨sp5, g5.trans (g4.trans (g3.trans g2))⟩,
    ⟨t56, t58.trans (word_succ i), ?_⟩, ⟨t510.trans (t46.trans t36), t512.trans (t47.trans t37)⟩,
    ?_, block2.spent spent5, ?_, ⟨lt, enough, few⟩⟩
  · exact t59.trans (t45.trans (t35.trans (word_succ i)))
  · exact { paused5 with words := paused5.words.pick rfl }
  intro j y inside at_
  rcases Nat.lt_succ_iff_lt_or_eq.mp inside with before | same
  · have gap (off : Nat) (le : off + 8 ≤ 24) :
        readLE m5 (table + word (24 * j) + BitVec.ofNat 64 off) 8 =
          readLE m3 (table + word (24 * j) + BitVec.ofNat 64 off) 8 := by
      rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
      exact inner5.read (.single (Segwit.gap_disjoint (by omega) (by omega) (by omega)))
    obtain ⟨one, two, three⟩ := taken2 j y before at_
    exact ⟨(gap 0 (by decide)).trans one, (gap 8 (by decide)).trans two,
      (gap 16 (by decide)).trans three⟩
  subst same
  obtain rfl : x = y := by rw [order] at at_; exact Option.some.inj at_
  have whole : m5 = puts m3 (table + word (24 * j))
      [(8, 8, r3 11), (16, 8, r3 12), (0, 8, r4 10)] := by
    rw [mem5, mem4]
    simp [puts, word]
  have first : readLE m5 (table + word (24 * j)) 8 = r4 10 := by
    rw [whole]
    simpa [word] using Segwit.puts_new (m := m3) (sp := table + word (24 * j)) (off := 0)
      (l := [(8, 8, r3 11), (16, 8, r3 12), (0, 8, r4 10)]) rfl
  refine ⟨by simpa using first.trans (t410.trans (t310.trans ptr2)), ?_, ?_⟩
  · rw [whole]
    exact (Segwit.puts_new (off := 8) rfl).trans (t311.trans len2)
  rw [whole]
  exact (Segwit.puts_new (off := 16) rfl).trans (t312.trans cap2)

/-- The loop takes the next `n` keys if they are on the stack. -/
theorem Taking.more (at_ : Taking p H I sp depth c start table room cost (d + n) i s)
    (env : Base p I c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (enough : i + n ≤ c.keys.length)
    (ready : ∀ j < n, ∃ x, c.keys.reverse[i + j]? = some x ∧
      Operand p I c.main start (d + (n - (j + 1))) x) :
    CheckedArrives p s (Taking p H I sp depth c start table room cost d (i + n)) := by
  induction n generalizing i s with
  | zero => exact ⟨s, .refl, at_⟩
  | succ n ih =>
    obtain ⟨x, order, place⟩ := ready 0 (Nat.succ_pos n)
    obtain ⟨t, path, next⟩ := at_.pass env frame (by omega) order place
    obtain ⟨u, more, done⟩ := ih next (by omega) fun j lt => by
      obtain ⟨y, order, place⟩ := ready (j + 1) (by omega)
      rw [show i + (j + 1) = i + 1 + j by omega] at order
      rw [show n + 1 - (j + 1 + 1) = n - (j + 1) by omega] at place
      exact ⟨y, order, place⟩
    rw [show i + 1 + n = i + (n + 1) by omega] at done
    exact ⟨u, path.trans more, done⟩

/-- The loop takes all keys of a full stack. -/
theorem Taking.finish
    (at_ : Taking p H I sp depth c start table room cost
      (c.below + (c.sigs.length + 2) + c.keys.length) 0 s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) :
    CheckedArrives p s (Taking p H I sp depth c start table room cost
      (c.below + (c.sigs.length + 2)) c.keys.length) := by
  have done := at_.more env.toBase frame (by omega) fun j lt => by
    obtain ⟨x, order, place⟩ := key_item (c := c) lt
    refine ⟨x, by rwa [Nat.zero_add], ?_⟩
    rw [Nat.add_assoc]
    exact env.operand frame place
  rwa [Nat.zero_add] at done

end BtcLean.Impl.ISA.RV64.Multisig
