import BtcLean.Impl.ISA.X86.ExecuteSigningBlankStep
import BtcLean.Impl.ISA.X86.ExecuteSigningCursor
import BtcLean.Impl.ISA.X86.ExecuteSigningSequenceStep
import BtcLean.Impl.ISA.X86.ExecuteSigningStep
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.LegacyTurn
import BtcLean.Impl.ISA.X86.LegacyWorking

/-!
  # The edit loops of calcSignatureHash on x86-64

  Checked claims:
  * The first loop gives the script code to the signed input and an empty
    script to every other input.
  * The output loop blanks every output before the signed index.
  * The sequence loop clears the sequence of every input except the signed
    one.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (pass)
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : Permissions} {H : GoHeap} {sp g ptr len cap : Word} {depth cost i j n : Nat}
  {I : Word → Prop} {start mem m : Memory} {l : Fields} {c : Copy} {s : State}

private theorem small_word (lt : j < 2 ^ 64) : (word j).toNat = j := Nat.mod_eq_of_lt lt

private theorem next_index : word j + 1 = word (j + 1) := by
  rw [word, word, BitVec.ofNat_add]
  rfl

private theorem times : (8 : Word) * word j = word (8 * j) := by
  rw [word, word, BitVec.ofNat_mul]
  rfl

/-- What a turn needs for a record in one of the two arrays: its table entry,
the record itself, and the distance to the write barrier flag. -/
private theorem Working.row (h : Working p H sp g depth I start mem l cost c m)
    (user : Canonical p) (flag : Opcodes p I start) {table base : Word} {width : Nat}
    (tables : (table, 8 * n) ∈ blocks c) (rows : (base, width * n) ∈ blocks c) (lt : j < n) :
    UserSpan p.readable (table + word (8 * j)) 8 ∧
      UserSpan p.writable (Spend.rowAt base width j) width ∧
      DisjointRead (Spend.rowAt base width j) width btcdAMD64Barrier 4 := by
  have own := h.objects.owned _ rows
  exact ⟨user.read ((h.objects.owned _ tables).read.field (8 * j) 8 (by dsimp only; omega)),
    user.write (row_span own.write lt),
    row_clear (n := n) (fun i hi => own.apart _ (flag.barrier.2 i hi).2) lt⟩

/-- A loop that makes its `n` turns and then leaves. -/
private theorem loop {inv : Nat → State → Prop} {post : State → Prop}
    (turn : ∀ j < n, ∀ u, inv j u → CheckedArrives p u (inv (j + 1)))
    (last : ∀ u, inv n u → CheckedArrives p u post) (le : j ≤ n) (now : inv j s) :
    CheckedArrives p s post := by
  induction left : n - j generalizing j s with
  | zero => exact last s ((show j = n by omega) ▸ now)
  | succ k ih =>
    exact arrives_bind (turn j (by omega) s now) fun t next => ih (by omega) next (by omega)

/-- The first loop replaces the script of every input. -/
theorem scripts (h : Working p H sp g depth I start mem l cost c s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (flag : Opcodes p I start) (deep : 8 ≤ depth) (few : c.numIn < 2 ^ 58) (small : i < 2 ^ 63)
    (table : (72, 8, c.ins) ∈ l) (many : (80, 8, word c.numIn) ∈ l)
    (run : Runs (here + 300) sp g s) (r0 : s.regs 0 = 0) (r2 : s.regs 2 = word c.numIn)
    (r6 : s.regs 6 = len) (r8 : s.regs 8 = ptr) (r9 : s.regs 9 = cap)
    (r10 : s.regs 10 = word i) :
    CheckedArrives p s fun t => Runs (here + 443) sp g t ∧ t.regs 10 = word i ∧
      t.mem = pass (scriptEdit c i ptr len cap) s.mem c.numIn := by
  have edits := scriptEdit_local (c := c) (i := i) (ptr := ptr) (len := len) (cap := cap)
  have still (j : Nat) (le : j ≤ c.numIn) : Working p H sp g depth I start mem l cost c
      (pass (scriptEdit c i ptr len cap) s.mem j) :=
    h.wrote (by simp [Copy.rows]) (edits.array h.room.fitsIn le)
  refine loop (n := c.numIn)
    (inv := Turn (here + 300) sp g [(2, word c.numIn), (6, len), (8, ptr), (9, cap), (10, word i)]
      (scriptEdit c i ptr len cap) s.mem) (fun j hj u at_ => ?_) (fun t at_ => ?_)
    (Nat.zero_le _) ⟨run, r0, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r6,
      List.forall_mem_cons.mpr ⟨r8, List.forall_mem_cons.mpr ⟨r9,
        List.forall_mem_singleton.mpr r10⟩⟩⟩⟩, rfl⟩
  · have live := still j hj.le
    rw [← at_.mem] at live
    have regs := at_.regs
    simp only [List.forall_mem_cons] at regs
    obtain ⟨u2, u6, u8, u9, u10, -⟩ := regs
    have u0 := at_.cursor
    have base : readLE u.mem (sp - 8 + 80) 8 = c.ins := by
      rw [above]; exact live.kept.holds _ table
    have count : readLE u.mem (sp - 8 + 88) 8 = word c.numIn := by
      rw [above]; exact live.kept.holds _ many
    have cursor : (word j).toNat = j := small_word (by omega)
    obtain ⟨entry, write, away⟩ := live.row user flag (n := c.numIn) (j := j) (table := c.ins)
      (base := c.inRow) (width := 96) (by simp [blocks]) (by simp [blocks]) hj
    have step := Execute.signingStep (sp := sp - 8) (dst := c.input j) (r := u.regs)
      (f := u.flags) (fs := u.fsBase) (m := u.mem) (code.now live.kept.frame) code.1
      (by rw [at_.runs.stack, BitVec.sub_add_cancel]) at_.runs.low at_.runs.high
      (by rw [u0, u2, word_signed (by omega), word_signed (by omega)]; exact_mod_cast hj)
      (lowerRead live.kept user deep)
      (by rw [u0, cursor, count, small_word (by omega)]; exact hj)
      (by rw [u0, base, times]; exact entry)
      (by rw [u0, base, times]; exact live.slotsIn j hj)
      write (user.read (flag.barrier.mono fun _ r => r.1)) (flag.now live.kept.frame).2 away
    refine arrives_mono (from_pc at_.runs.pc step) ?_
    rintro v ⟨vpc, v4, -, v14, -, v46, v47, v0, v2, v6, v8, v9, v10, vm⟩
    refine ⟨at_.runs.next vpc ⟨v4, v14, v46, v47⟩, by rw [v0, u0, next_index], ?_, ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨v2.trans u2, v6.trans u6, v8.trans u8, v9.trans u9, v10.trans u10, nofun⟩
    rw [vm, u0, u10, u8, u6, u9, at_.mem, pass, scriptEdit]
    by_cases same : j = i
    · simp only [same, ↓reduceIte]
      rfl
    have other : ¬word j = word i := fun eq => same ((word_eq_iff (by omega) small).mp eq)
    simp only [same, other, ↓reduceIte]
    rfl
  have live := still c.numIn le_rfl
  rw [← at_.mem] at live
  have regs := at_.regs
  simp only [List.forall_mem_cons] at regs
  refine arrives_mono (from_pc at_.runs.pc (Execute.signingDone (r := t.regs) (f := t.flags)
    (fs := t.fsBase) (m := t.mem) (code.now live.kept.frame) code.1
    (at_.cursor.trans regs.1.symm))) ?_
  rintro u ⟨upc, uregs, -, umem⟩
  exact ⟨at_.runs.next upc (by rw [uregs]; exact ⟨rfl, rfl, rfl, rfl⟩),
    by rw [uregs]; exact regs.2.2.2.2.1, umem.trans at_.mem⟩

/-- The output loop blanks every output before the signed index. -/
theorem blanks (h : Working p H sp g depth I start mem l cost c s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (flag : Opcodes p I start) (deep : 8 ≤ depth) (few : c.numOut < 2 ^ 60)
    (inside : i < c.numOut) (table : (96, 8, c.outs) ∈ l) (many : (104, 8, word (i + 1)) ∈ l)
    (inputs : (80, 8, word c.numIn) ∈ l) (run : Runs (here + 736) sp g s) (r0 : s.regs 0 = 0)
    (r10 : s.regs 10 = word i) :
    CheckedArrives p s fun t => Runs (here + 832) sp g t ∧ t.regs 0 = 0 ∧
      t.regs 1 = word c.numIn ∧ t.regs 10 = word i ∧ t.mem = pass (blankEdit c) s.mem i := by
  have edits := blankEdit_local (c := c)
  have still (j : Nat) (le : j ≤ c.numOut) : Working p H sp g depth I start mem l cost c
      (pass (blankEdit c) s.mem j) :=
    h.wrote (by simp [Copy.rows]) (edits.array h.room.fitsOut le)
  refine loop (n := i) (inv := Turn (here + 736) sp g [(10, word i)] (blankEdit c) s.mem)
    (fun j hj u at_ => ?_) (fun t at_ => ?_) (Nat.zero_le _)
    ⟨run, r0, List.forall_mem_singleton.mpr r10, rfl⟩
  · have live := still j (by omega)
    rw [← at_.mem] at live
    have u10 := at_.regs (10, word i) (.head _)
    have u0 := at_.cursor
    dsimp only at u10
    have base : readLE u.mem (sp - 8 + 104) 8 = c.outs := by
      rw [above]; exact live.kept.holds _ table
    have count : readLE u.mem (sp - 8 + 112) 8 = word (i + 1) := by
      rw [above]; exact live.kept.holds _ many
    have cursor : (word j).toNat = j := small_word (by omega)
    obtain ⟨entry, write, away⟩ := live.row user flag (n := c.numOut) (j := j) (table := c.outs)
      (base := c.outRow) (width := 32) (by simp [blocks]) (by simp [blocks]) (by omega)
    have rows := live.objects.owned (c.outRow, 32 * c.numOut) (by simp [blocks])
    have stack : DisjointRead (c.output j) 32 (sp - 8) 304 := by
      have low := (rows.callee live.kept.frame (k := 8) (d := 0) (top := 304) deep
        (by dsimp only [layout]; decide)).frame (off := 0) (l := 304)
        (live.kept.frame.callee (k := 8) (d := 0) (top := 304) deep
          (by dsimp only [layout]; decide) rfl) (by dsimp only [StackArea.callee]; decide)
      rw [show (StackArea.callee ⟨sp, depth, layout.top⟩ 8 0 304).sp + word 0 = sp - 8 from
        BitVec.add_zero _] at low
      exact row_clear low.flip (by omega)
    have gap := row_clear (live.away (r := (c.outRow, 32 * c.numOut)) (by simp [Copy.rows])).2
      (j := j) (by omega)
    have step := Execute.signingBlankStep (sp := sp - 8) (dst := c.output j) (r := u.regs)
      (f := u.flags) (fs := u.fsBase) (m := u.mem) (code.now live.kept.frame) code.1
      (lowerRead live.kept user deep) (by rw [at_.runs.stack, BitVec.sub_add_cancel]) at_.runs.low
      at_.runs.high
      (by rw [u0, u10, word_signed (by omega), word_signed (by omega)]; exact_mod_cast hj)
      (by rw [u0, cursor, count, small_word (by omega)]; omega)
      (by rw [u0, base, times]; exact entry)
      (by rw [u0, base, times]; exact live.slotsOut j (by omega))
      write stack
      (by rw [u0, base, times]; exact gap.field (8 * j) 8 (by omega))
      (user.read (flag.barrier.mono fun _ r => r.1)) (flag.now live.kept.frame).2 away
    refine arrives_mono (from_pc at_.runs.pc step) ?_
    rintro v ⟨vpc, v4, -, v14, -, v46, v47, v10, v0, vm⟩
    refine ⟨at_.runs.next vpc ⟨v4, v14, v46, v47⟩, by rw [v0, u0, next_index],
      List.forall_mem_singleton.mpr (v10.trans u10), ?_⟩
    rw [vm, at_.mem, pass, blankEdit]
    rfl
  have live := still i inside.le
  rw [← at_.mem] at live
  have t10 := at_.regs (10, word i) (.head _)
  refine arrives_mono (from_pc at_.runs.pc (Execute.signingBlankExit (sp := sp - 8) (r := t.regs)
    (f := t.flags) (fs := t.fsBase) (m := t.mem) (code.now live.kept.frame) code.1
    (lowerRead live.kept user deep) (by rw [at_.runs.stack, BitVec.sub_add_cancel])
    (at_.cursor.trans t10.symm))) ?_
  rintro u ⟨upc, u4, -, u14, -, u46, u47, u10, u0, u1, umem⟩
  exact ⟨at_.runs.next upc ⟨u4, u14, u46, u47⟩, u0, by
    rw [u1, above]; exact live.kept.holds _ inputs, u10.trans t10, umem.trans at_.mem⟩

/-- The sequence loop clears the sequence of every input except the signed
one. SIGHASH_NONE and SIGHASH_SINGLE have their own copies of the loop. -/
theorem sequences (none : Bool) (h : Working p H sp g depth I start mem l cost c s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (flag : Opcodes p I start) (deep : 8 ≤ depth) (few : c.numIn < 2 ^ 58) (small : i < 2 ^ 63)
    (table : (72, 8, c.ins) ∈ l) (many : (80, 8, word c.numIn) ∈ l)
    (run : Runs (here + if none then 897 else 832) sp g s) (r0 : s.regs 0 = 0)
    (r1 : s.regs 1 = word c.numIn) (r10 : s.regs 10 = word i) :
    CheckedArrives p s fun t => Runs (here + 521) sp g t ∧ t.regs 10 = word i ∧
      t.mem = pass (sequenceEdit c i) s.mem c.numIn := by
  have edits := sequenceEdit_local (c := c) (i := i)
  have still (j : Nat) (le : j ≤ c.numIn) : Working p H sp g depth I start mem l cost c
      (pass (sequenceEdit c i) s.mem j) :=
    h.wrote (by simp [Copy.rows]) (edits.array h.room.fitsIn le)
  refine loop (n := c.numIn) (inv := Turn (here + if none then 897 else 832) sp g
    [(1, word c.numIn), (10, word i)] (sequenceEdit c i) s.mem) (fun j hj u at_ => ?_)
    (fun t at_ => ?_) (Nat.zero_le _)
    ⟨run, r0, List.forall_mem_cons.mpr ⟨r1, List.forall_mem_singleton.mpr r10⟩, rfl⟩
  · have live := still j hj.le
    rw [← at_.mem] at live
    have regs := at_.regs
    simp only [List.forall_mem_cons] at regs
    obtain ⟨u1, u10, -⟩ := regs
    have u0 := at_.cursor
    have base : readLE u.mem (sp - 8 + 80) 8 = c.ins := by
      rw [above]; exact live.kept.holds _ table
    have count : readLE u.mem (sp - 8 + 88) 8 = word c.numIn := by
      rw [above]; exact live.kept.holds _ many
    have cursor : (word j).toNat = j := small_word (by omega)
    obtain ⟨entry, write, -⟩ := live.row user flag (n := c.numIn) (j := j) (table := c.ins)
      (base := c.inRow) (width := 96) (by simp [blocks]) (by simp [blocks]) hj
    have step := Execute.signingSequenceStep none (sp := sp - 8) (dst := c.input j) (r := u.regs)
      (f := u.flags) (fs := u.fsBase) (m := u.mem) (code.now live.kept.frame) code.1
      (by rw [at_.runs.stack, BitVec.sub_add_cancel])
      (by rw [u0, u1, word_signed (by omega), word_signed (by omega)]; exact_mod_cast hj)
      (lowerRead live.kept user deep)
      (by rw [u0, cursor, count, small_word (by omega)]; exact hj)
      (by rw [u0, base, times]; exact entry)
      (by rw [u0, base, times]; exact live.slotsIn j hj) write
    refine arrives_mono (from_pc at_.runs.pc step) ?_
    rintro v ⟨vpc, v4, -, v14, -, v46, v47, v10, v0, v1, vm⟩
    refine ⟨at_.runs.next vpc ⟨v4, v14, v46, v47⟩, by rw [v0, u0, next_index],
      List.forall_mem_cons.mpr ⟨v1.trans u1, List.forall_mem_singleton.mpr (v10.trans u10)⟩, ?_⟩
    rw [vm, u0, u10, at_.mem, pass, sequenceEdit]
    by_cases same : j = i
    · simp only [same, ↓reduceIte]
    have other : ¬word j = word i := fun eq => same ((word_eq_iff (by omega) small).mp eq)
    simp only [same, other, ↓reduceIte]
  have live := still c.numIn le_rfl
  rw [← at_.mem] at live
  have regs := at_.regs
  simp only [List.forall_mem_cons] at regs
  refine arrives_mono (from_pc at_.runs.pc (Execute.signingSequenceExit none (r := t.regs)
    (f := t.flags) (fs := t.fsBase) (m := t.mem) (code.now live.kept.frame) code.1
    (at_.cursor.trans regs.1.symm))) ?_
  rintro u ⟨upc, uregs, -, umem⟩
  exact ⟨at_.runs.next upc (by rw [uregs]; exact ⟨rfl, rfl, rfl, rfl⟩),
    by rw [uregs]; exact regs.2.1, umem.trans at_.mem⟩

end BtcLean.Impl.ISA.X86.Legacy
