import BtcLean.Impl.ISA.X86.GoMakes
import BtcLean.Impl.ISA.X86.MultisigBetween

/-!
  # The signatures move to records in btcd's opcodeCheckMultiSig on x86-64

  Checked claims:
  * One pass of the second loop pops one signature, allocates a record for it
    and puts the address of the record into the next cell of the table.
  * The loop takes all signatures.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Item Record sig_item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {C : Word → Prop}
  {sp g vm link keys sigs ptr rec : Word} {depth : Nat} {c : Call} {cur : Cursor}
  {index i n k d ops cost left len cap fee hashFee checkFee : Nat} {flags : Script.Flags}
  {script : List UInt8} {start first : Memory} {s : State} {w : Nat → Word} {recs : List Word}
  {x : Item}

/-- The words of the frame during one pass. -/
abbrev passingWords (vm link keys sigs : Word) (n k i : Nat) : Segwit.Fields :=
  [(224, 8, word i), (120, 8, word k), (112, 8, word i), (280, 8, sigs), (208, 8, word k),
    (168, 8, word n), (320, 8, keys), (216, 8, word n), (336, 8, vm + 288), (632, 8, vm),
    (592, 8, link)]

/-- The loop asks for the next signature. -/
theorem takeSig (h : Kept p H layout sp g depth I start first
      ((208, 8, word k) :: countWords vm link keys n ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 1330) sp g s) (regs : FilingRegs sigs n k i s.regs)
    (more : i < k) (small : k < 2 ^ 63) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        (passingWords vm link keys sigs n k i ++ buffers w) cost m ∧
      Enters btcdAMD64NipNBase (here + 1387) sp g m u ∧ u.regs 0 = vm + 288 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  obtain ⟨r0, r8, r6, r3, r1, r2⟩ := regs
  have int {i : Nat} (small : i < 2 ^ 63) : (word i).toInt = i := word_signed small
  refine from_pc run.pc ?_
  go_step text run [r0]
  go_put user code h text 280 8 sigs rfl
  go_step text run [r8]
  go_put user code h text 112 8 (word i) rfl
  go_step text run [r6, r3]
  rw [ite_eq_right (by
    rw [int (i := k) small, int (i := i) (by omega)]
    simpa using (show ¬(k : Int) ≤ i by omega))]
  go_step text run [r1]
  go_put user code h text 120 8 (word k) rfl
  go_step text run [r6]
  go_put user code h text 224 8 (word i) rfl
  go_step text run []
  go_spill user code h text 67 1
  go_step text run [known% h 336 8 (vm + 288)]
  go_forget h (passingWords vm link keys sigs n k i ++ buffers w)
  exact ⟨h.get user 336 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The opcode saves the slice and asks for a record. -/
theorem askRecord (h : Kept p H layout sp g depth I start first
      (passingWords vm link keys sigs n k i ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 1387) sp g s) (t0 : s.regs 0 = ptr)
    (t3 : s.regs 3 = word len) (t1 : s.regs 1 = word cap) (t7 : s.regs 7 = 0) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        ((72, 8, word len) :: (256, 8, ptr) :: (96, 8, word cap) ::
          passingWords vm link keys sigs n k i ++ buffers w) cost m ∧
      Enters btcdAMD64NewObjectBase (here + 1426) sp g m u ∧
      u.regs 0 = GoType.parsed.base := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [t7]
  rw [ite_eq_right (by decide)]
  go_step text run [t1]
  go_put user code h text 96 8 (word cap) rfl
  go_step text run [t0]
  go_put user code h text 256 8 ptr rfl
  go_step text run [t3]
  go_put user code h text 72 8 (word len) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2881280#64 = GoType.parsed.base by decide⟩

/-- The address of the last cell in the way the code computes it. -/
theorem top_cell (n : Nat) : word (n + 1) <<< 3 + -8 = word (8 * n) := by
  rw [word, word, BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = x
  bv_decide

/-- The opcode fills the record, puts its address into the next cell and
advances. -/
theorem Paused.fileSig (h : Paused p H I sp depth c start first d ops cost
      ((72, 8, word len) :: (256, 8, ptr) :: (96, 8, word cap) ::
          passingWords c.vm c.back keys sigs n k i) s.mem)
    (b : Block p H I sp c.vm depth rec 32 s.mem) (place : Placed H sp first rec 32)
    (b' : Block p H I sp c.vm depth sigs (8 * k) s.mem) (place' : Placed H sp first sigs (8 * k))
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (flag : Opcodes p I start) (run : Runs (here + 1426) sp c.thread s) (t0 : s.regs 0 = rec)
    (more : i < k) (small : k < 2 ^ 32) :
    CheckedArrives p s fun u => (Runs (here + 1330) sp c.thread u ∧
        FilingRegs sigs n k (i + 1) u.regs) ∧
      Paused p H I sp depth c start first d ops cost
        ((208, 8, word k) :: countWords c.vm c.back keys n) u.mem ∧
      ∃ m, GoSpent H sp [(rec, 32)] 0 s.mem m ∧ Changes [(rec, 24)] s.mem m ∧
        SliceAt m rec ptr (word len) (word cap) ∧
        GoSpent H sp [(sigs, 8 * k)] 0 m u.mem ∧
        u.mem = storeLE 8 m (sigs + word (8 * i)) rec := by
  have ex := code.1
  have k' := h.stage.kept
  have text := code.now k'.frame
  dsimp only at text ex
  have above : Above ((72, 8, word len) :: (256, 8, ptr) :: (96, 8, word cap) ::
    passingWords c.vm c.back keys sigs n k i) := of_decide_eq_true rfl
  refine from_pc run.pc ?_
  go_step text run [known% k' 72 8 (word len), t0]
  refine ⟨k'.get user 72 8 (by decide), ?_⟩
  refine h.store user code b place above 8 8 rfl (by decide) fun m1 eq1 h e1 text => ?_
  have k' := h.stage.kept
  go_step text run [known% k' 96 8 (word cap), t0]
  refine ⟨k'.get user 96 8 (by decide), ?_⟩
  refine h.store user code (b.spent e1) place above 16 8 rfl (by decide)
    fun m2 eq2 h e2 text => ?_
  have quiet : readLE m2 (here + 8735632#64) 4 = 0 := (flag.now h.frame).2
  have wall := barrier_at ▸ user.read (flag.barrier.mono fun _ h => h.1)
  have k' := h.stage.kept
  go_step text run [quiet]
  refine ⟨wall, ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [known% k' 256 8 ptr]
  refine ⟨k'.get user 256 8 (by decide), ?_⟩
  go_step text run [t0]
  refine h.store user code ((b.spent e1).spent e2) place above 0 8 (BitVec.add_zero _).symm
    (by decide) fun m3 eq3 h e3 text => ?_
  have k' := h.stage.kept
  go_step text run [known% k' 112 8 (word i), known% k' 120 8 (word k), word_succ]
  refine ⟨k'.get user 112 8 (by decide), k'.get user 120 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [word_nat (n := k) (by omega), word_nat (n := i + 1) (by omega)]
    simpa using (show ¬k < i + 1 by omega))]
  go_step text run [known% k' 280 8 sigs]
  refine ⟨k'.get user 280 8 (by decide), k'.get user 67 1 (by decide), ?_⟩
  have quiet : readLE m3 (here + 8735632#64) 4 = 0 := (flag.now h.frame).2
  go_step text run [quiet]
  refine ⟨wall, ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [top_cell, ← BitVec.add_assoc, t0]
  refine h.store user code (((b'.spent e1).spent e2).spent e3) place' above (8 * i) 8 rfl (by omega)
    fun m4 eq4 h e4 text => ?_
  have k' := h.stage.kept
  go_step text 1330 run [known% k' 224 8 (word i), known% k' 216 8 (word n),
    known% k' 208 8 (word k), word_succ]
  exact ⟨k'.get user 224 8 (by decide), k'.get user 216 8 (by decide),
    k'.get user 208 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    h.forget (by simp [passingWords, countWords]), m3, (e1.trans e2).trans e3,
    row_writes eq1 eq2 eq3, row_slice eq1 eq2 eq3, e4, eq4⟩

/-- One pass of the loop. -/
theorem Filing.pass
    (at_ : Filing p H I sp depth c flags start first keys sigs cost (left + 1) recs s)
    (env : Base p I c start) (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (limit : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length) (lt : recs.length < c.sigs.length)
    (order : c.sigs.reverse[recs.length]? = some x)
    (item : ISA.Multisig.Operand p I c.main start left x)
    (room : cost + (recs.length + 1) * H.charge 32 ≤ H.room first) :
    Served p lib (fun t => ∃ rec, Filing p H I sp depth c flags start first keys sigs cost left
      (recs ++ [rec]) t) s := by
  obtain ⟨run, regs, paused, tables, placed, young⟩ := at_
  have user := needs.user
  -- The opcode asks for the next signature.
  refine .block (takeSig paused.begin needs.code user needs.deep run regs lt (by omega))
    fun t ⟨m, k, enters, t0, t3⟩ => ?_
  have ⟨h, e⟩ := paused.finish k
  have tables := tables_far tables paused.lower e far_frame
  -- nipN returns it.
  refine .block (h.nip env needs enters (of_decide_eq_true rfl) t0 t3 item (of_decide_eq_true rfl))
    fun u ⟨⟨run, u0, u3, u1, u7⟩, h2, e2⟩ => ?_
  have tables := tables_far tables h.lower e2 (far_pop (by decide))
  -- The opcode gets the record.
  refine .block (askRecord h2.begin needs.code user needs.deep run u0 u3 u1 u7)
    fun v ⟨m, k, enters, v0⟩ => ?_
  obtain ⟨d, fits, makes⟩ := needs.makes
  have used := h2.grown.room
  have wide : cost + recs.length * H.charge 32 + H.charge 32 =
      cost + (recs.length + 1) * H.charge 32 := by rw [Nat.succ_mul]; omega
  refine k.make (k := .parsed) makes enters needs.create fits (of_decide_eq_true rfl)
    (needs.types _ (.head _)) v0 (by change 0 + H.charge 32 ≤ _; omega) (of_decide_eq_true rfl)
    (by decide) fun y run k own fresh => ?_
  change Fresh p H (y.regs 0) 32 _ _ at fresh
  have ⟨h3, e3⟩ := h2.finish k
  have young' : Placed H sp first (y.regs 0) 32 := .inl (fresh.before h2.grown).free
  have block := h2.fresh env fresh (by decide)
  have miss := tables.miss fresh.free
  have away : DisjointRead (y.regs 0) 32 sp 640 := GoHeap.free_apart fresh.free (by
    have := h2.frame.slot (off := 0) (k := 640) (show 0 + 640 ≤ 640 by decide)
    simpa [word] using this.mono fun _ safe => safe.live)
  have tables := tables_far tables h2.lower e3 far_frame
  -- It stores the slice and the address of the record.
  refine .block (h3.fileSig block young' tables.sigBlock placed needs.code user needs.flag run rfl
    lt (by omega)) fun z ⟨⟨run, regs⟩, h4, m, e4, writes, slice, e5, eq⟩ => .done ⟨y.regs 0, ?_⟩
  have span : 8 * recs.length + 8 ≤ 8 * c.sigs.length := by omega
  have inner : Changes [(sigs + word (8 * recs.length), 8)] m z.mem := by
    rw [eq]
    exact .store (off := 0) (width := 8) (.head _) (by decide) (BitVec.add_zero _).symm _ _
  -- The new record joins the tables.
  have tables := tables.keep e4 (.single miss.1)
    (fun j before => .single (miss.2.1.field (8 * j) 8 (by omega)))
    fun rec mem => .single (miss.2.2 rec mem)
  have e6 : GoSpent H sp [(sigs + word (8 * recs.length), 8)] 0 m z.mem :=
    ⟨e5.grown, fun x _ off => inner x off⟩
  have tables := tables.keep e6
    (.single (tables.apart.flip.storeField (8 * recs.length) 8 span))
    (fun j before => .single (Segwit.gap_disjoint (by omega) (by omega) (by omega)))
    fun rec mem => .single ((tables.clear rec mem).2.flip.storeField (8 * recs.length) 8 span)
  have last (off n : Nat) (fits : off + n ≤ 32) : readLE z.mem (y.regs 0 + BitVec.ofNat 64 off) n =
      readLE m (y.regs 0 + BitVec.ofNat 64 off) n :=
    inner.read (.single ((miss.2.1.flip.storeField (8 * recs.length) 8 span).field off n fits))
  have record : Record flags (y.regs 0) x m := by
    refine ⟨slice, .inl ?_⟩
    have gap : DisjointRead (y.regs 0) 24 (y.regs 0 + 25) 1 := by
      simpa using Segwit.gap_disjoint (sp := y.regs 0) (b := 0) (k := 24) (c := 25) (n := 1)
        (by decide) (by decide) (by decide)
    refine (writes.read (.single gap)).trans ?_
    have none := fresh.zero 25 (by decide)
    rw [word] at none
    simp [readLE, none]
  have size : (recs ++ [y.regs 0]).length = recs.length + 1 := by simp
  refine ⟨run, size ▸ regs, ?_, ?_, placed, fun rec mem => ?_⟩
  · rw [size, show cost + (recs.length + 1) * H.charge 32 =
      cost + recs.length * H.charge 32 + 0 + (0 + H.charge 32) by rw [← wide]; omega]
    exact h4
  · refine tables.add ((block.spent e4).spent e5) miss away ?_ lt fun y' at_ => ?_
    · rw [eq]
      exact Scan.read_eight _ _ _
    obtain rfl : x = y' := Option.some.inj (order.symm.trans at_)
    exact record.same last
  rcases List.mem_append.mp mem with mem | mem
  · exact young rec mem
  exact List.mem_singleton.mp mem ▸ young'

/-- The loop takes the next `n` signatures. -/
theorem Filing.more
    (at_ : Filing p H I sp depth c flags start first keys sigs cost (left + n) recs s)
    (env : Base p I c start) (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (limit : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length)
    (enough : recs.length + n ≤ c.sigs.length)
    (ready : ∀ j < n, ∃ x, c.sigs.reverse[recs.length + j]? = some x ∧
      ISA.Multisig.Operand p I c.main start (left + (n - (j + 1))) x)
    (room : cost + c.sigs.length * H.charge 32 ≤ H.room first) :
    Served p lib (fun t => ∃ all, all.length = recs.length + n ∧
      Filing p H I sp depth c flags start first keys sigs cost left all t) s := by
  induction n generalizing recs s with
  | zero => exact .done ⟨recs, rfl, at_⟩
  | succ n ih =>
    obtain ⟨x, order, item⟩ := ready 0 (Nat.succ_pos n)
    have pays : (recs.length + 1) * H.charge 32 ≤ c.sigs.length * H.charge 32 :=
      Nat.mul_le_mul_right _ (by omega)
    refine (at_.pass env needs limit (by omega) order item (by omega)).bind
      fun t ⟨rec, next⟩ => ?_
    have size : (recs ++ [rec]).length = recs.length + 1 := by simp
    refine (ih next (by omega) fun j lt => ?_).mono fun u ⟨all, many, done⟩ =>
      ⟨all, by omega, done⟩
    obtain ⟨y, order, item⟩ := ready (j + 1) (by omega)
    rw [show recs.length + (j + 1) = (recs ++ [rec]).length + j by omega] at order
    rw [show n + 1 - (j + 1 + 1) = n - (j + 1) by omega] at item
    exact ⟨y, order, item⟩

/-- The loop takes all signatures of a full stack. -/
theorem Filing.finish
    (at_ : Filing p H I sp depth c flags start first keys sigs cost (c.below + 1 + c.sigs.length)
      [] s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (room : cost + c.sigs.length * H.charge 32 ≤ H.room first) :
    Served p lib (fun t => ∃ all, all.length = c.sigs.length ∧
      Filing p H I sp depth c flags start first keys sigs cost (c.below + 1) all t) s := by
  refine (at_.more env.toBase needs env.counts (by simp) (fun j lt => ?_) room).mono
    fun u ⟨all, many, done⟩ => ⟨all, by simpa using many, done⟩
  obtain ⟨x, order, item⟩ := sig_item (c := c) lt
  refine ⟨x, by simpa using order, ?_⟩
  rw [Nat.add_assoc]
  exact env.operand item

end BtcLean.Impl.ISA.X86.Multisig
