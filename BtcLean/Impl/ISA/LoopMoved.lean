import BtcLean.Impl.ISA.LoopHeadless
import BtcLean.Impl.ISA.LoopWitnessJob

/-!
  # The start of a witness script on another table of the main stack

  verifyWitnessProgram puts the items of the witness on the main stack. If they do not fit in
  the table of this stack, then they go to a longer table. This module says that the loop is then
  ready for the first opcode of the witness script. It does not depend on the architecture.

  Checked claims:
  * `Primed.moved`: this holds for every table that the loop may write and that is apart from
    its other words. The header of the main stack may change.
  * `Primed.fresh_apart`: a range that was free before is such a table.
  * `Primed.main_apart`: the old table is such a table too.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)

/-- The loop with the table `main` for its main stack. It has `rows` rows. -/
def Job.moved (j : Job) (main : Word) (rows : Nat) : Job :=
  { j with pl := { j.pl with main := main, rows := rows } }

/-- The words of the loop between two scripts outside the table of the main stack. -/
def restCells (pl : Place) (conds : Word) (room : Nat) : List (Word × Nat) :=
  openWords pl.vm ++ [(pl.alt, 24 * 1000), (conds, 8 * room)]

variable {j : Job} {w : Turn} {m heap : Memory} {cost cap spare rows : Nat}
  {table text main : Word} {script : List UInt8} {items : List Item} {J : Word → Prop}
  {ex : List (Word × Nat)} {r : Word × Nat}

/-- They are cells. -/
theorem rest_cells {version : Script.SigVersion} {conds : Word} {room : Nat}
    (mem : r ∈ restCells j.pl conds room) : r ∈ cells j.pl conds room version := by
  simp only [restCells, cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at *
  tauto

/-- The table and these words are the cells of a witness script. -/
theorem moved_cells {conds : Word} {room : Nat}
    (mem : r ∈ cells (j.moved main rows).pl conds room .witnessV0) :
    r ∈ restCells j.pl conds room ∨ r = (main, 24 * rows) := by
  simp only [restCells, cells, tapWords, Job.moved, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at *
  tauto

/-- A range that was free at the start is apart from all words of the loop. -/
theorem Primed.fresh_apart (h : Primed j w m) (fresh : ∀ x, Hits r x → ¬j.H.live m x)
    (q : Word × Nat)
    (mem : q ∈ stillWords j.pl.vm ∨ q ∈ restCells j.pl w.conds w.room) : Apart q r :=
  fun x one two => h.fresh_clear (fresh x two) (mem.imp_right rest_cells) one

/-- The old table is apart from the other words of the loop. -/
theorem Primed.main_apart (h : Primed j w m) (q : Word × Nat)
    (mem : q ∈ stillWords j.pl.vm ∨ q ∈ restCells j.pl w.conds w.room) :
    Apart q (j.pl.main, 24 * j.pl.rows) := by
  have main_ : (j.pl.main, 24 * j.pl.rows) ∈ cells j.pl w.conds w.room j.ctx.sigVersion :=
    List.mem_of_getElem? (i := 5) rfl
  refine mem.elim (fun mem => h.holds.clear q mem _ main_) fun mem => ?_
  have pairs := h.holds.apart
  unfold cells at pairs
  rw [List.pairwise_append, List.pairwise_append] at pairs
  obtain ⟨⟨_, two, cross⟩, _, _⟩ := pairs
  rcases List.mem_append.mp mem with mem | mem
  · exact cross q mem _ (.head _)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at two
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact two.1.1.symm
    · exact two.1.2.symm

/-- The loop is ready for the witness script. The items are in the table `main` with `rows` rows.
The header of the main stack may have changed, and the premises of the opcode proofs do not need
its old value. The set `J` has the new inputs, and none of them is in a word that the loop
owns. -/
theorem Primed.moved (h : Primed j w m) (E : Extra j w ex m)
    (guard : Span (headless j.pl.vm w.I) (w.g + 16) 8)
    (spent : GoSpent j.H w.a.sp (ex ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m heap)
    (frame : GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap)
    (clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨ r ∈ restCells j.pl w.conds w.room →
      ¬Hits r x)
    (closed : w.st.conditions = [])
    (wide : 1003 ≤ rows ∧ rows + 1000 < 2 ^ 31) (lined : main.toNat % 8 = 0)
    (own : GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) main (24 * rows) heap)
    (away : ∀ q, q ∈ stillWords j.pl.vm ∨ q ∈ restCells j.pl w.conds w.room →
      Apart q (main, 24 * rows))
    (header : readLE heap (j.pl.vm + 288) 8 = main ∧ readLE heap (j.pl.vm + 304) 8 = word rows)
    (stack : Stacked j.p (fun x => w.I x ∨ J x) heap (j.pl.vm + 296) main rows items)
    (scripts : readLE heap (j.pl.vm + 128) 8 = table ∧
      readLE heap (j.pl.vm + 136) 8 = word (j.pl.count + 1))
    (entry : ScriptAt j.p (fun x => w.I x ∨ J x) heap table j.pl.count text cap script)
    (index : readLE heap (j.pl.vm + 152) 8 = word j.pl.count)
    (zeros : readLE heap (j.pl.vm + 328) 8 = 0 ∧ readLE heap (j.pl.vm + 376) 8 = 0 ∧
      readLE heap (j.pl.vm + 168) 8 = 0)
    (token : TokenAt j.pl.vm text script.length cap 0 heap ∧
      readLE heap (j.pl.vm + 208) 4 = 0xffffffff)
    (parsed : Spend.Parses script)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (more : j.extra (fun x => w.I x ∨ J x) heap)
    (enough : script.length * j.fee + spare ≤ j.H.room heap) :
    Primed ((j.witness table text cap script).moved main rows)
      (w.start J (items.map Item.bytes) 0 spare) heap := by
  obtain ⟨same, -, slice, fields⟩ := h.spread_header E guard spent
  have old := h.holds
  have e := old.engine
  have record := old.record
  rw [closed] at record
  have small := e.read.1
  have part {off n : Nat} (add k : Nat) (kept : ∀ x, Hits (j.pl.vm + word off, n) x → heap x = m x)
      (fits : off + n ≤ 440) (inner : add + k ≤ n) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part kept (e.read.field off n fits).1 inner
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  -- The fixed fields of the engine outside the header.
  have fixed {o n : Nat} (mem : (j.pl.vm + word o, n) ∈ fixedWords j.pl.vm) (add k : Nat)
      (inner : add + k ≤ n) (fits : o + add + k ≤ 440)
      (apart : o + add + k ≤ 288 ∨ 312 ≤ o + add) :
      readLE heap (j.pl.vm + word (o + add)) k = readLE m (j.pl.vm + word (o + add)) k := by
    refine read_kept (P := headless j.pl.vm w.I) same
      ⟨(e.read.field (o + add) k (by omega)).1, fun i lt => ⟨?_, ?_⟩⟩
    · have := (e.fixed _ mem).2 (add + i) (by dsimp only; omega)
      rwa [show j.pl.vm + word (o + add) + BitVec.ofNat 64 i =
        j.pl.vm + word o + BitVec.ofNat 64 (add + i) by
          rw [word, word, BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega]
    · exact field_apart small (o + add) k 288 24 (by omega) (by omega) _ (hits_offset lt)
  have flags : readLE heap j.pl.vm 4 = readLE m j.pl.vm 4 := by
    have := fixed (o := 0) (n := 128) (by simp [fixedWords, word]) 0 4 (by decide) (by decide)
      (by decide)
    simpa [word] using this
  have three : (j.pl.vm + word 304, 24) ∈ fixedWords j.pl.vm := by simp [fixedWords, word]
  have four : (j.pl.vm + word 336, 16) ∈ fixedWords j.pl.vm := by simp [fixedWords, word]
  have join {r : Word × Nat} (own : GoOwned j.p j.H w.a w.I r.1 r.2 m)
      (away : ∀ x, J x → ¬Hits r x) : GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) r.1 r.2 heap :=
    { own.after spent.grown with
      apart := fun x mem => mem.elim (own.apart x) fun new => Nat.le_of_not_lt (away x new) }
  have pairs := old.apart
  unfold cells at pairs
  rw [List.pairwise_append, List.pairwise_append] at pairs
  obtain ⟨⟨one, two, cross⟩, -, -⟩ := pairs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true] at two
  exact {
    frame := frame
    area := h.area
    holds := {
      owned := fun r mem => (moved_cells mem).elim
        (fun mem => join (old.owned r (rest_cells mem)) fun x new => clear x new r (.inr mem))
        fun eq => eq ▸ own
      apart := by
        change (openWords j.pl.vm ++ [(main, 24 * rows), (j.pl.alt, 24 * 1000),
          (w.conds, 8 * w.room)] ++ []).Pairwise Apart
        rw [List.append_nil, List.pairwise_append]
        refine ⟨one, ?_, fun q mem r here => ?_⟩
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
          exact ⟨⟨(away _ (.inr (by simp [restCells]))).symm,
            (away _ (.inr (by simp [restCells]))).symm⟩, two.2⟩
        · rcases List.mem_cons.mp here with rfl | here
          · exact away q (.inr (List.mem_append_left _ mem))
          · exact cross q mem r (.tail _ here)
      still := fun r mem => join (old.still r mem) fun x new => clear x new r (.inl mem)
      clear := fun r mem q two => (moved_cells two).elim
        (fun two => old.clear r mem q (rest_cells two)) fun eq => eq ▸ away r (.inl mem)
      engine := {
        lined := ⟨e.lined.1, lined, e.lined.2.2⟩
        read := e.read
        write := e.write
        fixed := fun r mem => (e.fixed r mem).mono fun _ => .inl
        flags := flags.trans e.flags
        main := header
        wide := wide
        alt := ⟨(fixed three 16 8 (by decide) (by decide) (by decide)).trans e.alt.1,
          (fixed four 0 8 (by decide) (by decide) (by decide)).trans e.alt.2⟩
        lax := ⟨(fixed three 8 1 (by decide) (by decide) (by decide)).trans e.lax.1,
          (fixed four 8 1 (by decide) (by decide) (by decide)).trans e.lax.2⟩
        scripts := scripts
        index := ⟨index, Nat.lt_succ_self _⟩
        record := entry.record
        size := entry.size
        code := entry.code
        tap := (part (off := 384) (n := 48) 40 8 fields (by decide) (by decide)).trans e.tap }
      stack := ⟨items, rfl, stack⟩
      altStack := ⟨[], rfl, zeros.1, Nat.zero_le _, trivial, nofun⟩
      record := ⟨(part (off := 352) (n := 24) 0 8 slice (by decide) (by decide)).trans record.1,
        (part (off := 352) (n := 24) 8 8 slice (by decide) (by decide)).trans record.2.1,
        (part (off := 352) (n := 24) 16 8 slice (by decide) (by decide)).trans record.2.2⟩
      conditions := ⟨old.conditions.1, Nat.zero_le _, old.conditions.2.2.1, trivial⟩
      count := ⟨zeros.2.1, Nat.zero_le _⟩
      separator := ⟨zeros.2.2, Nat.zero_le _⟩
      tap := trivial }
    token := ⟨token.1, Nat.zero_le _⟩
    position := ⟨(congrArg (·.truncate 32 + 1) token.2).trans
      (show (0xffffffff : Word).truncate 32 + 1 = 0#32 by decide), le_rfl⟩
    nested := le_rfl
    parsed := parsed
    parses := parsed
    reaches := ⟨[], rfl⟩
    mode := fun _ _ => ⟨mode.1,
      (part (off := 384) (n := 48) 8 8 fields (by decide) (by decide)).trans_ne mode.2.1,
      (part (off := 384) (n := 48) 0 8 fields (by decide) (by decide)).trans mode.2.2⟩
    extra := more
    enough := by
      rw [Job.hoard_other (by change Script.SigVersion.witnessV0 ≠ _; decide)]
      exact enough }

end BtcLean.Impl.ISA.Loop
