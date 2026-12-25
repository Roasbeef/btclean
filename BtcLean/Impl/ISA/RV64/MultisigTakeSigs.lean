import BtcLean.Impl.ISA.RV64.MultisigFiling
import BtcLean.Impl.ISA.RV64.MultisigPops
import BtcLean.Impl.ISA.RV64.MultisigRecords
import BtcLean.Impl.ISA.RV64.MultisigSigs
import BtcLean.Impl.ISA.RV64.MultisigTable

/-!
  # The signatures move to records in btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * One pass of the second loop pops one signature, allocates a record for it
    and puts the address of the record into the next cell of the table.
  * The loop takes all signatures.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Operand Seen Record sig_item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (puts look)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs : Word} {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e cost d i n : Nat}
  {flags : Script.Flags} {script : List UInt8} {start : Memory} {s : State} {recs : List Word}
  {x : Item}

/-- One pass of the loop. -/
theorem Filing.pass (at_ : Filing p H I sp depth c flags start keys sigs cost (d + 1) recs s)
    (env : Base p I c start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (makes : GoType.Makes p lib H e)
    (lt : recs.length < c.sigs.length) (order : c.sigs.reverse[recs.length]? = some x)
    (place : Operand p I c.main start d x)
    (room : cost + (recs.length + 1) * H.charge 32 ≤ H.room start) :
    Served p lib (fun t => ∃ rec, Filing p H I sp depth c flags start keys sigs cost d
      (recs ++ [rec]) t) s := by
  obtain ⟨pc, ⟨stack, thread⟩, ⟨r6, r8, r9⟩, ⟨r10, r12⟩, paused, tables⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread r6 r8 r9 r10 r12 paused tables
  subst pc
  have limit := frame.counts
  -- The opcode asks for the next signature.
  refine .block (askSig (r := r) (env.seat paused.frame frame) stack r8 r6
    (by rw [word_int (by omega), word_int (by omega)]; omega) (paused.words.get rfl))
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, t10, t11, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 t10 t11 mem1
  subst pc1
  rw [r9, r10, r12] at mem1
  obtain ⟨paused1, spent1⟩ := paused.puts (n := 520)
    (q := (288, sigs) :: (128, word recs.length) :: (136, word c.sigs.length) ::
      (240, word recs.length) :: filingWords c keys) frame mem1 rfl (by decide) rfl
  have tables1 := tables.spent paused.lower spent1 (.frame (by decide))
  -- nipN returns it.
  refine .block (env.nip (s := ⟨_, r1, m1⟩) paused1.frame frame place
    paused1.items rfl link1 (by decide) sp1 (g1.trans thread) t10 t11)
    fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2, ptr2, len2, cap2, nil2, spent2, depth2⟩ => ?_
  dsimp only at pc2 sp2 g2 ptr2 len2 cap2 nil2 spent2 depth2
  subst pc2
  have paused2 := paused1.pop (n := 0) env frame (spent2.wider (by simp) le_rfl) rfl (by decide)
    depth2
  have tables2 := tables1.spent paused1.lower spent2 (.engine (off := 296) (by decide))
  -- The opcode asks for the record.
  refine .block (askRecord (r := r2) (env.seat paused2.frame frame) sp2 nil2)
    fun ⟨_, r3, m3⟩ ⟨pc3, link3, sp3, g3, type3, mem3⟩ => ?_
  dsimp only at pc3 link3 sp3 g3 type3 mem3
  rw [ptr2, len2, cap2] at mem3
  obtain ⟨paused3, spent3⟩ := paused2.puts (n := 520)
    (q := (112, word x.cap) :: (88, word x.bytes.length) :: (272, x.ptr) :: (288, sigs) ::
      (128, word recs.length) :: (136, word c.sigs.length) ::
      (240, word recs.length) :: filingWords c keys) frame mem3 rfl (by decide) rfl
  have tables3 := tables2.spent paused2.lower spent3 (.frame (by decide))
  have wide : cost + recs.length * H.charge 32 + H.charge 32 = cost + (recs.length + 1) *
      H.charge 32 := by rw [Nat.succ_mul]; omega
  refine paused3.object env frame makes rfl .parsed (env.data _ (.tail _ (.tail _ (.head _)))) pc3
    link3 (by decide) sp3 (g3.trans g2) type3 (wide ▸ room)
    fun r4 m4 sp4 g4 paused4 read write align free live zero spent4 => ?_
  change Paused _ _ _ _ _ _ _ _ _ (cost + recs.length * H.charge 32 + H.charge 32) _ _ at paused4
  rw [wide] at paused4
  change Span p.readable (r4 10) 32 at read
  change Span p.writable (r4 10) 32 at write
  change ∀ i, i < 32 → _ at free live zero
  have block4 := paused3.fresh read write free live (align (by decide))
  have miss := tables3.miss free
  have tables4 := tables3.spent paused3.lower spent4 (.frame (by decide))
  -- The opcode stores the length and the capacity of the slice.
  have barrier := env.barrier
  have far : DisjointRead (r4 10) 32 btcdRV64Barrier 4 := fun j hj =>
    block4.own.apart _ (barrier.1.2 j hj).2
  have wall : DataAccess p.readable btcdRV64Barrier 4 := ⟨by decide, barrier.1.mono fun _ h => h.1⟩
  have closed {d ops spent w heap} (h : Paused p H I sp depth c start d ops spent w heap) :
      readLE heap btcdRV64Barrier 4 = 0 :=
    (h.frame.read (barrier.1.mono fun _ h => h.2)).trans barrier.2
  have apart : DisjointRead (r4 10) 32 sp 648 :=
    GoHeap.free_apart free (by
      have := paused3.frame.slot (off := 0) (k := 648) (show 0 + 648 ≤ 648 by decide)
      simpa [word] using this.mono fun _ safe => safe.live)
  refine .block (fillSig (r := r4) (env.seat paused4.frame frame) sp4 rfl
    (paused4.words.get (off := 88) rfl) (paused4.words.get (off := 112) rfl)
    (paused4.words.get (off := 272) rfl) write (align (by decide)) wall (closed paused4) far apart)
    fun ⟨_, r5, m5⟩ ⟨pc5, sp5, g5, t55, t510, mem5⟩ => ?_
  dsimp only at pc5 sp5 g5 t55 t510 mem5
  subst pc5
  -- It stores the address of the signature.
  have inner5 : Changes [(r4 10, 32)] m4 m5 := by
    rw [mem5]
    simpa [word] using Segwit.puts_changes (m := m4) (sp := r4 10) (parts := [(0, 32)])
      (l := [(8, 8, word x.bytes.length), (16, 8, word x.cap)]) rfl
  obtain ⟨paused5, spent5⟩ := paused4.stored block4 inner5 rfl
  refine .block (fitSig (r := r5) (env.seat paused5.frame frame) sp5
    (by rw [t510]; exact ⟨align (by decide), by simpa using write.field 0 8 (by decide)⟩)
    (by rw [t510]; simpa using apart.storeField 0 8 (by decide))
    (paused5.words.get (off := 128) rfl) (paused5.words.get (off := 136) rfl)
    (paused5.words.get (off := 288) rfl)
    (by rw [word_succ, word_nat (by omega), word_nat (by omega)]; omega))
    fun ⟨_, r6, m6⟩ ⟨pc6, sp6, g6, t65, t66, t610, t611, mem6⟩ => ?_
  dsimp only at pc6 sp6 g6 t65 t66 t610 t611 mem6
  subst pc6
  rw [t510, t55] at mem6
  have inner6 : Changes [(r4 10, 32)] m4 m6 := by
    refine inner5.trans ?_
    rw [mem6]
    exact Changes.store (off := 0) (width := 8) (.head _) (by decide) (by simp) _ _
  obtain ⟨paused6, spent6⟩ := paused4.stored block4 inner6 rfl
  -- It loads the address of the next cell.
  refine .block (seekSig (r := r6) (env.seat paused6.frame frame) sp6 wall (closed paused6))
    fun ⟨_, r7, m7⟩ ⟨pc7, sp7, g7, t75, t76, t79, t710, t711, mem7⟩ => ?_
  dsimp only at pc7 sp7 g7 t75 t76 t79 t710 t711 mem7
  subst pc7 mem7
  have cell : r7 9 = sigs + word (8 * recs.length) := by
    rw [t79, t611, t65, word, word, BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 recs.length = w
    bv_decide
  have span : 8 * recs.length + 8 ≤ 8 * c.sigs.length := by omega
  have hold := tables4.sigBlock.own.write.field (8 * recs.length) 8 span
  have lined : (sigs + word (8 * recs.length)).toNat % 8 = 0 := by
    have := tables4.sigBlock.align
    have := hold.1
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  -- It stores the address of the record and advances.
  refine .block (nextSig (r := r7) (env.seat paused6.frame frame) sp7
    (paused6.words.get (off := 224) rfl) (paused6.words.get (off := 240) rfl)
    (by rw [cell]; exact ⟨lined, hold⟩)
    (by
      rw [cell]
      exact (tables4.sigBlock.below paused4.lower).storeField (8 * recs.length) 8 span))
    fun ⟨_, r8, m8⟩ ⟨pc8, sp8, g8, t86, t88, t89, t810, t812, mem8⟩ => .done ⟨r4 10, ?_⟩
  dsimp only at pc8 sp8 g8 t86 t88 t89 t810 t812 mem8
  subst pc8
  rw [cell, t710, t610, t510] at mem8
  have inner8 : Changes [(sigs + word (8 * recs.length), 8)] m7 m8 := by
    rw [mem8]
    exact Changes.store (off := 0) (width := 8) (.head _) (by decide) (by simp) _ _
  have block6 := tables4.sigBlock.spent spent6
  obtain ⟨paused8, spent8⟩ := paused6.stored block6 (Segwit.changes_inner inner8 span) rfl
  -- The new record joins the tables.
  have tables6 := tables4.keep spent6 (.single miss.1)
    (fun j before => .single (miss.2.1.field (8 * j) 8 (by omega)))
    fun rec mem => .single (miss.2.2 rec mem)
  have spent9 : GoSpent H sp [(sigs + word (8 * recs.length), 8)] 0 m7 m8 :=
    ⟨spent8.grown, fun x _ off => inner8 x off⟩
  have tables8 := tables6.keep spent9
    (.single (tables4.apart.flip.storeField (8 * recs.length) 8 span))
    (fun j before => .single (Segwit.gap_disjoint (by omega) (by omega) (by omega)))
    fun rec mem => .single ((tables4.clear rec mem).2.flip.storeField (8 * recs.length) 8 span)
  have last (off n : Nat) (fits : off + n ≤ 32) :
      readLE m8 (r4 10 + BitVec.ofNat 64 off) n = readLE m7 (r4 10 + BitVec.ofNat 64 off) n :=
    inner8.read (.single ((miss.2.1.flip.storeField (8 * recs.length) 8 span).field off n fits))
  have whole : m7 = puts m4 (r4 10)
      [(8, 8, word x.bytes.length), (16, 8, word x.cap), (0, 8, x.ptr)] := by
    rw [mem6, mem5]
    simp [puts, word]
  have record : Record flags (r4 10) x m7 := by
    rw [whole]
    refine ⟨⟨Segwit.puts_new (off := 0) rfl, Segwit.puts_new (off := 8) rfl,
      Segwit.puts_new (off := 16) rfl⟩, .inl ?_⟩
    refine (Segwit.puts_old (off := 25) (n := 1) rfl).trans ?_
    have none := zero 25 (by decide)
    simp [readLE, none]
  refine ⟨rfl, ⟨sp8, g8.trans (g7.trans (g6.trans (g5.trans g4)))⟩, ⟨t86, ?_, ?_⟩,
    ⟨t810.trans (t75.trans t65), t812.trans (t76.trans t66)⟩, ?_, ?_⟩
  · rw [List.length_append]
    exact t88.trans (word_succ _)
  · rw [List.length_append]
    exact t89.trans (t711.trans (t611.trans (word_succ _)))
  · have done : Paused p H I sp depth c start _ _ _ (filingWords c keys) m8 :=
      { paused8 with words := paused8.words.pick rfl }
    rw [List.length_append]
    exact done
  refine tables8.add ((block4.spent spent6).spent spent8) miss apart ?_ lt fun y at_ => ?_
  · rw [mem8]
    exact Scan.read_eight _ _ _
  obtain rfl : x = y := by rw [order] at at_; exact Option.some.inj at_
  exact record.same last

/-- The loop takes the next `n` signatures if they are on the stack. -/
theorem Filing.more (at_ : Filing p H I sp depth c flags start keys sigs cost (d + n) recs s)
    (env : Base p I c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (makes : GoType.Makes p lib H e) (enough : recs.length + n ≤ c.sigs.length)
    (ready : ∀ j < n, ∃ x, c.sigs.reverse[recs.length + j]? = some x ∧
      Operand p I c.main start (d + (n - (j + 1))) x)
    (room : cost + c.sigs.length * H.charge 32 ≤ H.room start) :
    Served p lib (fun t => ∃ all, all.length = recs.length + n ∧
      Filing p H I sp depth c flags start keys sigs cost d all t) s := by
  induction n generalizing recs s with
  | zero => exact .done ⟨recs, rfl, at_⟩
  | succ n ih =>
    obtain ⟨x, order, place⟩ := ready 0 (Nat.succ_pos n)
    have pays : (recs.length + 1) * H.charge 32 ≤ c.sigs.length * H.charge 32 :=
      Nat.mul_le_mul_right _ (by omega)
    refine (at_.pass env frame makes (by omega) order place (by omega)).bind
      fun t ⟨rec, next⟩ => ?_
    have size : (recs ++ [rec]).length = recs.length + 1 := by simp
    refine (ih next (by omega) fun j lt => ?_).mono fun u ⟨all, many, done⟩ =>
      ⟨all, by omega, done⟩
    obtain ⟨y, order, place⟩ := ready (j + 1) (by omega)
    rw [show recs.length + (j + 1) = (recs ++ [rec]).length + j by omega] at order
    rw [show n + 1 - (j + 1 + 1) = n - (j + 1) by omega] at place
    exact ⟨y, order, place⟩

/-- The loop takes all signatures of a full stack. -/
theorem Filing.finish
    (at_ : Filing p H I sp depth c flags start keys sigs cost (c.below + 1 + c.sigs.length) [] s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (makes : GoType.Makes p lib H e)
    (room : cost + c.sigs.length * H.charge 32 ≤ H.room start) :
    Served p lib (fun t => ∃ all, all.length = c.sigs.length ∧
      Filing p H I sp depth c flags start keys sigs cost (c.below + 1) all t) s := by
  refine (at_.more env.toBase frame makes (by simp) (fun j lt => ?_) room).mono
    fun u ⟨all, many, done⟩ => ⟨all, by simpa using many, done⟩
  obtain ⟨x, order, place⟩ := sig_item (c := c) lt
  refine ⟨x, by simpa using order, ?_⟩
  rw [Nat.add_assoc]
  exact env.operand frame place

end BtcLean.Impl.ISA.RV64.Multisig
