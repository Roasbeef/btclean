import BtcLean.Impl.ISA.X86.MultisigTaking

/-!
  # btcd's opcodeCheckMultiSig takes the keys on x86-64

  Checked claims:
  * One pass of the loop moves the next key from the main stack to the table.
  * At the end of the loop the table holds every key.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Item key_item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Impl.ISA.X86.Pop (top_slot)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {C : Word → Prop}
  {sp g vm link table ptr : Word} {depth : Nat} {c : Call} {cur : Cursor}
  {index i n d ops cost left len cap fee hashFee checkFee : Nat} {flags : Script.Flags}
  {script : List UInt8} {start first : Memory} {s : State} {w : Nat → Word} {x : Item}

/-- The words of the frame during one pass. -/
abbrev takingWords (vm link table : Word) (n i : Nat) : Segwit.Fields :=
  [(232, 8, word i), (176, 8, word n), (168, 8, word i), (320, 8, table), (216, 8, word n),
    (336, 8, vm + 288), (632, 8, vm), (592, 8, link)]

/-- The loop asks for the next key. -/
theorem takeKey (h : Kept p H layout sp g depth I start first (spare% w [(216, 8, word n),
      (336, 8, vm + 288), (632, 8, vm), (592, 8, link)]) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 644) sp g s) (regs : TakingRegs vm table n i s.regs)
    (more : i < n) (small : n < 2 ^ 63) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        (takingWords vm link table n i ++ buffers w) cost m ∧
      Enters btcdAMD64NipNBase (here + 709) sp g m u ∧ u.regs 0 = vm + 288 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  obtain ⟨r0, r3, r1, r2, r6, r8⟩ := regs
  have int {i : Nat} (small : i < 2 ^ 63) : (word i).toInt = i := word_signed small
  refine from_pc run.pc ?_
  go_step text run [r8]
  go_put user code h text 168 8 (word i) rfl
  go_step text run [r0]
  go_put user code h text 320 8 table rfl
  go_step text run [r6, r3]
  rw [ite_eq_right (by
    rw [int (i := n) small, int (i := i) (by omega)]
    simpa using (show ¬(n : Int) ≤ i by omega))]
  go_step text run [r6]
  go_put user code h text 232 8 (word i) rfl
  go_step text run [r1]
  go_put user code h text 176 8 (word n) rfl
  go_step text run []
  go_spill user code h text 67 1
  go_step text run [known% h 336 8 (vm + 288)]
  go_forget h (takingWords vm link table n i ++ buffers w)
  exact ⟨h.get user 336 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The place of the write barrier flag. -/
theorem barrier_at : here + 8735632#64 = btcdAMD64Barrier := by decide

/-- The three words of a slice header. -/
theorem row_slice {m1 m2 m3 m4 : Memory} {a ptr len cap : Word}
    (one : m2 = storeLE 8 m1 (a + 8) len) (two : m3 = storeLE 8 m2 (a + 16) cap)
    (three : m4 = storeLE 8 m3 a ptr) : SliceAt m4 a ptr len cap := by
  rw [show a = a + 0 from (BitVec.add_zero a).symm] at three
  subst one two three
  refine ⟨Scan.read_eight _ _ _, ?_, ?_⟩ <;>
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- The three stores change the 24 bytes of the header. -/
theorem row_writes {m1 m2 m3 m4 : Memory} {a ptr len cap : Word}
    (one : m2 = storeLE 8 m1 (a + 8) len) (two : m3 = storeLE 8 m2 (a + 16) cap)
    (three : m4 = storeLE 8 m3 a ptr) : Changes [(a, 24)] m1 m4 := by
  subst one two three
  refine (Changes.store (off := 8) (width := 8) (.head _) (by decide) rfl _ len).trans ?_
  refine (Changes.store (off := 16) (width := 8) (.head _) (by decide) rfl _ cap).trans ?_
  exact .store (off := 0) (width := 8) (.head _) (by decide) (BitVec.add_zero _).symm _ _

/-- A field of a row. -/
theorem field_at (table : Word) (a b : Nat) :
    table + word a + BitVec.ofNat 64 b = table + word (a + b) := by
  rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]

/-- The opcode stores the key in the next row. -/
theorem Paused.fileKey (h : Paused p H I sp depth c start first d ops cost
      (takingWords c.vm c.back table n i) s.mem)
    (b : Block p H I sp c.vm depth table (24 * n) s.mem) (place : Placed H sp first table (24 * n))
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (flag : Opcodes p I start) (run : Runs (here + 709) sp c.thread s) (t0 : s.regs 0 = ptr)
    (t3 : s.regs 3 = word len) (t1 : s.regs 1 = word cap) (t7 : s.regs 7 = 0) (more : i < n)
    (small : n < 2 ^ 32) :
    CheckedArrives p s fun u => (Runs (here + 644) sp c.thread u ∧
        TakingRegs c.vm table n (i + 1) u.regs) ∧
      Paused p H I sp depth c start first d ops cost
        ((216, 8, word n) :: (fixedWords c).tail) u.mem ∧
      GoSpent H sp [(table, 24 * n)] 0 s.mem u.mem ∧
      Changes [(table + word (24 * i), 24)] s.mem u.mem ∧
      SliceAt u.mem (table + word (24 * i)) ptr (word len) (word cap) := by
  have ex := code.1
  have k := h.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [t7]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 168 8 (word i), known% k 176 8 (word n), word_succ]
  refine ⟨k.get user 168 8 (by decide), k.get user 176 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [word_nat (n := n) (by omega), word_nat (n := i + 1) (by omega)]
    simpa using (show ¬n < i + 1 by omega))]
  go_step text run [known% k 320 8 table]
  refine ⟨k.get user 320 8 (by decide), k.get user 67 1 (by decide), ?_⟩
  have fits : 24 * i + 24 ≤ 24 * n := by omega
  have above : Above (takingWords c.vm c.back table n i) := of_decide_eq_true rfl
  go_step text run [top_slot i, ← BitVec.add_assoc, t3]
  refine h.store user code b place above (24 * i + 8) 8 (field_at _ _ _) (by omega)
    fun m1 eq1 h e1 text => ?_
  go_step text run [top_slot i, ← BitVec.add_assoc, t1]
  refine h.store user code (b.spent e1) place above (24 * i + 16) 8 (field_at _ _ _) (by omega)
    fun m2 eq2 h e2 text => ?_
  have quiet : readLE m2 (here + 8735632#64) 4 = 0 := (flag.now h.frame).2
  go_step text run [quiet]
  refine ⟨barrier_at ▸ user.read (flag.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [top_slot i, ← BitVec.add_assoc, t0]
  refine h.store user code ((b.spent e1).spent e2) place above (24 * i) 8 rfl (by omega)
    fun m3 eq3 h e3 text => ?_
  have k := h.stage.kept
  go_step text 644 run [known% k 232 8 (word i), known% k 216 8 (word n), known% k 632 8 c.vm,
    word_succ]
  exact ⟨k.get user 232 8 (by decide), k.get user 216 8 (by decide), k.get user 632 8 (by decide),
    by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, h.forget (by simp [fixedWords, takingWords]),
    (e1.trans e2).trans e3, row_writes eq1 eq2 eq3, row_slice eq1 eq2 eq3⟩

/-- The loop takes the next key. -/
theorem Taking.pass (at_ : Taking p H I sp depth c start first table cost (left + 1) i s)
    (env : Base p I c start) (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (few : c.keys.length ≤ 20) (more : i < c.keys.length)
    (order : c.keys.reverse[i]? = some x) (item : ISA.Multisig.Operand p I c.main start left x) :
    CheckedArrives p s (Taking p H I sp depth c start first table cost left (i + 1)) := by
  obtain ⟨run, regs, paused, block, placed, taken, -⟩ := at_
  refine arrives_bind (takeKey paused.begin needs.code needs.user needs.deep run regs more
    (by omega)) fun t ⟨m, k, enters, t0, t3⟩ => ?_
  have ⟨h, e⟩ := paused.finish k
  have clear := block_far block paused.lower far_frame
  have rows := taken.spent e block.own.safe (by omega) clear
  have b := block.spent e
  refine arrives_bind (h.nip env needs enters (of_decide_eq_true rfl) t0 t3 item
    (of_decide_eq_true rfl)) fun u ⟨⟨run, u0, u3, u1, u7⟩, h2, e2⟩ => ?_
  have rows := rows.spent e2 b.own.safe (by omega) (block_far b h.lower (far_pop (by decide)))
  have b := b.spent e2
  refine arrives_mono (h2.fileKey b placed needs.code needs.user needs.flag run u0 u3 u1 u7 more
    (by omega)) fun v ⟨⟨run, regs⟩, h3, e3, writes, slice⟩ => ?_
  exact ⟨run, regs, h3, b.spent e3, placed, rows.add writes order slice (by omega), more⟩

/-- The loop takes the next `n` keys. -/
theorem Taking.more (at_ : Taking p H I sp depth c start first table cost (left + n) i s)
    (env : Base p I c start) (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (few : c.keys.length ≤ 20) (enough : i + n ≤ c.keys.length)
    (ready : ∀ j < n, ∃ x, c.keys.reverse[i + j]? = some x ∧
      ISA.Multisig.Operand p I c.main start (left + (n - (j + 1))) x) :
    CheckedArrives p s (Taking p H I sp depth c start first table cost left (i + n)) := by
  induction n generalizing i s with
  | zero => exact ⟨by rw [at_.run.pc]; decide, _, .refl, at_⟩
  | succ n ih =>
    obtain ⟨x, order, item⟩ := ready 0 (Nat.succ_pos n)
    refine arrives_bind (at_.pass env needs few (by omega) order item) fun t next => ?_
    rw [show i + (n + 1) = i + 1 + n by omega]
    refine ih next (by omega) fun j lt => ?_
    obtain ⟨y, order, item⟩ := ready (j + 1) (by omega)
    rw [show i + (j + 1) = i + 1 + j by omega] at order
    rw [show n + 1 - (j + 1 + 1) = n - (j + 1) by omega] at item
    exact ⟨y, order, item⟩

/-- The loop takes all keys of a full stack. -/
theorem Taking.finish
    (at_ : Taking p H I sp depth c start first table cost
      (c.below + (c.sigs.length + 2) + c.keys.length) 0 s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C) :
    CheckedArrives p s (Taking p H I sp depth c start first table cost
      (c.below + (c.sigs.length + 2)) c.keys.length) := by
  have done := at_.more env.toBase needs env.counts.1 (by omega) fun j lt => by
    obtain ⟨x, order, item⟩ := key_item (c := c) lt
    refine ⟨x, by rwa [Nat.zero_add], ?_⟩
    rw [Nat.add_assoc]
    exact env.operand item
  rwa [Nat.zero_add] at done

/-- After the last key the opcode asks for the number of signatures. -/
theorem countAsk (h : Kept p H layout sp g depth I start first (spare% w [(216, 8, word n),
      (336, 8, vm + 288), (632, 8, vm), (592, 8, link)]) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 644) sp g s) (regs : TakingRegs vm table n n s.regs) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        ([(168, 8, word n), (320, 8, table), (216, 8, word n), (336, 8, vm + 288), (632, 8, vm),
          (592, 8, link)] ++ buffers w) cost m ∧
      Enters btcdAMD64StackPopIntBase (here + 965) sp g m u ∧ u.regs 0 = vm + 288 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  obtain ⟨r0, r3, r1, r2, r6, r8⟩ := regs
  refine from_pc run.pc ?_
  go_step text run [r8]
  go_put user code h text 168 8 (word n) rfl
  go_step text run [r0]
  go_put user code h text 320 8 table rfl
  go_step text run [r6, r3]
  rw [ite_eq_left (by simp)]
  go_step text run [known% h 336 8 (vm + 288)]
  go_forget h ([(168, 8, word n), (320, 8, table), (216, 8, word n), (336, 8, vm + 288),
    (632, 8, vm), (592, 8, link)] ++ buffers w)
  exact ⟨h.get user 336 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Multisig
