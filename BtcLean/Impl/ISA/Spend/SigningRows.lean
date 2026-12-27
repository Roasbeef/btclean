import BtcLean.Impl.ISA.Spend.SigningEdits
import BtcLean.Impl.ISA.Spend.SigningInputRow
import BtcLean.Impl.ISA.Spend.SigningOutputRow
import BtcLean.Impl.ISA.Spend.SigningRoom

/-!
  # The records after the edits of calcSignatureHash

  Checked claims:
  * After the first loop every input keeps its outpoint and sequence. The
    signed input has the script header, and every other input has none.
  * The output loop blanks exactly the outputs before the signed index.
  * The sequence loop clears exactly the sequences of the other inputs.
-/

namespace BtcLean.Impl.ISA.Spend.Signing

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {c : Copy} {m heap out : Memory} {i q : Nat} {ptr len cap : Word}
  {blanked cleared : Bool}

/-- All records after some of the edits. -/
structure Rows (c : Copy) (m : Memory) (i : Nat) (ptr len : Word) (blanked cleared : Bool)
    (heap : Memory) : Prop where
  /-- The inputs. Only the signed one has a script, and it keeps its sequence. -/
  input : ∀ q < c.numIn, InputRow m heap (c.input q) (if q = i then ptr else 0)
    (if q = i then len else 0) (cleared && !decide (q = i))
  /-- The outputs. Those before the signed index may be blank. -/
  output : ∀ q < c.numOut, OutputRow m heap (c.output q) (blanked && decide (q < i))

private theorem InputRow.after {row : Word} {clear : Bool} (h : InputRow m heap row ptr len clear)
    (same : ∀ b < 96, out (row + word b) = heap (row + word b)) :
    InputRow m out row ptr len clear where
  outpoint b hb := (same b (by omega)).trans (h.outpoint b hb)
  ptr := (read_same (off := 40) (count := 8) same (by decide)).trans h.ptr
  len := (read_same (off := 48) (count := 8) same (by decide)).trans h.len
  full := by
    rw [show readLE out (row + 48) 8 = _ from read_same (off := 48) (count := 8) same (by decide),
      show readLE out (row + 56) 8 = _ from read_same (off := 56) (count := 8) same (by decide)]
    exact h.full
  sequence := (read_same (off := 88) (count := 4) same (by decide)).trans h.sequence

private theorem OutputRow.after {row : Word} {blank : Bool} (h : OutputRow m heap row blank)
    (same : ∀ b < 32, out (row + word b) = heap (row + word b)) : OutputRow m out row blank where
  same no b hb := (same b hb).trans (h.same no b hb)
  blank yes := by
    obtain ⟨value, ptr, len, cap⟩ := h.blank yes
    have first := read_same (off := 0) (count := 8) same (by decide)
    rw [show row + word 0 = row from BitVec.add_zero _] at first
    exact ⟨first.trans value, (read_same (off := 8) (count := 8) same (by decide)).trans ptr,
      (read_same (off := 16) (count := 8) same (by decide)).trans len,
      (read_same (off := 24) (count := 8) same (by decide)).trans cap⟩

/-- Steps that spare the two arrays keep the records. -/
theorem Rows.still (rows : Rows c m i ptr len blanked cleared heap)
    (same : ∀ r ∈ c.rows, ∀ b < r.2, out (r.1 + word b) = heap (r.1 + word b)) :
    Rows c m i ptr len blanked cleared out where
  input q hq := (rows.input q hq).after fun b hb => by
    have inside : 96 * q + b < 96 * c.numIn := by omega
    have eq := same (c.inRow, _) (by simp [Copy.rows]) _ inside
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at eq
  output q hq := (rows.output q hq).after fun b hb => by
    have inside : 32 * q + b < 32 * c.numOut := by omega
    have eq := same (c.outRow, _) (by simp [Copy.rows]) _ inside
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at eq

/-- The fields of an input record after its script is replaced. -/
private theorem written (row : Word) (enough : len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63) :
    InputRow m (install m row ptr len cap) row ptr len false := by
  unfold install
  have len_ : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (row + 48) len) (row + 56) cap) (row + 40)
      ptr) (row + 48) 8 = len := by
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  refine ⟨fun b hb => ?_, Scan.read_eight _ _ _, len_, ?_, ?_⟩
  · have outside (off : Nat) (low : 40 ≤ off ∧ off < 96) (m : Memory) (v : Word) :
        storeLE 8 m (row + BitVec.ofNat 64 off) v (row + word b) = m (row + word b) := by
      unfold storeLE
      refine ite_eq_right ?_
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact (outside 40 (by decide) _ _).trans
      ((outside 56 (by decide) _ _).trans (outside 48 (by decide) _ _))
  · rw [len_, DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      show readLE _ (row + 56) 8 = cap from Scan.read_eight _ _ _]
    exact enough
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
    DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
    DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  rfl

/-- The records after the first loop. -/
theorem Rows.scripts (room : Room c) (enough : len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63) :
    Rows c m i ptr len false false (pass (scriptEdit c i ptr len cap) m c.numIn) where
  input q hq := by
    have edits := scriptEdit_local (c := c) (i := i) (ptr := ptr) (len := len) (cap := cap)
    have row := fun b (hb : b < 96) => edits.row (m := m) room.fitsIn le_rfl hq hb
    refine InputRow.after ?_ row
    unfold scriptEdit
    by_cases same : q = i
    · simp only [same, ↓reduceIte, decide_true, Bool.not_true, Bool.and_false]
      exact written _ enough
    simp only [same, ↓reduceIte, decide_false, Bool.not_false, Bool.and_true]
    exact written _ ⟨le_rfl, by decide⟩
  output q hq := by
    have edits := scriptEdit_local (c := c) (i := i) (ptr := ptr) (len := len) (cap := cap)
    refine ⟨fun _ b hb => ?_, nofun⟩
    exact (edits.array room.fitsIn le_rfl).byte
      (.single ((row_clear room.apart.flip hq).flip)) hb

/-- The fields of a blank output record. -/
private theorem blank_row (row : Word) : readLE (blankRecord m row) row 8 = -1 ∧
    readLE (blankRecord m row) (row + 8) 8 = 0 ∧ readLE (blankRecord m row) (row + 16) 8 = 0 ∧
      readLE (blankRecord m row) (row + 24) 8 = 0 := by
  unfold blankRecord
  refine ⟨?_, Scan.read_eight _ _ _, ?_, ?_⟩
  · have gap (off : Word) (far : ∀ i : Fin 8, 8 ≤ (0 + BitVec.ofNat 64 i.val - off).toNat) :
        DisjointRead (row + off) 8 row 8 := by
      have := DisjointRead.atOffsets row (dst := off) (src := 0) far
      rwa [show row + (0 : Word) = row from BitVec.add_zero row] at this
    rw [(gap 8 (by decide)).read_store, (gap 24 (by decide)).read_store,
      (gap 16 (by decide)).read_store]
    exact Scan.read_eight _ _ _
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  exact Scan.read_eight _ _ _

/-- The records after the output loop. -/
theorem Rows.blanks (rows : Rows c m i ptr len false cleared heap) (room : Room c)
    (inside : i ≤ c.numOut) : Rows c m i ptr len true cleared (pass (blankEdit c) heap i) where
  input q hq := (rows.input q hq).after fun b hb =>
    ((blankEdit_local (c := c)).array room.fitsOut inside).byte
      (.single (row_clear room.apart hq).flip) hb
  output q hq := by
    have edits := blankEdit_local (c := c)
    by_cases early : q < i
    · refine ⟨fun no => by simp [early] at no, fun _ => ?_⟩
      have fresh : OutputRow m (blankRecord heap (c.output q)) (c.output q) true :=
        ⟨nofun, fun _ => blank_row _⟩
      exact (fresh.after fun b hb => edits.row room.fitsOut inside early hb).blank rfl
    refine ⟨fun _ b hb => ?_, fun yes => by simp [early] at yes⟩
    exact (edits.later room.fitsOut hq (Nat.le_of_not_lt early) hb).trans
      ((rows.output q hq).same rfl b hb)

/-- A cleared sequence reads as zero. -/
private theorem cleared_word (m : Memory) (a : Word) : readLE (storeLE 4 m a 0) a 4 = 0 := by
  have off (i : Nat) (hi : i < 4) : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  simp only [readLE, storeLE, off 0 (by decide), off 1 (by decide), off 2 (by decide),
    off 3 (by decide), Nat.reduceLT, ↓reduceIte, Nat.reduceMul]
  decide

/-- The records after the sequence loop. -/
theorem Rows.sequences (rows : Rows c m i ptr len blanked false heap) (room : Room c) :
    Rows c m i ptr len blanked true (pass (sequenceEdit c i) heap c.numIn) where
  input q hq := by
    have edits := sequenceEdit_local (c := c) (i := i)
    have row := fun b (hb : b < 96) => edits.row (m := heap) room.fitsIn le_rfl hq hb
    have before := rows.input q hq
    refine InputRow.after ?_ row
    unfold sequenceEdit
    by_cases same : q = i
    · simpa [same] using before
    have kept (off n : Nat) (low : off + n ≤ 88) :
        readLE (storeLE 4 heap (c.input q + 88) 0) (c.input q + BitVec.ofNat 64 off) n =
          readLE heap (c.input q + BitVec.ofNat 64 off) n := by
      refine DisjointRead.read_field _ _ _ _ _ _ _ fun k => ?_
      have := k.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
      omega
    simp only [same, ↓reduceIte, decide_false, Bool.not_false,
      Bool.and_true] at before ⊢
    refine ⟨fun b hb => ?_, (kept 40 8 (by decide)).trans before.ptr,
      (kept 48 8 (by decide)).trans before.len, ?_, ?_⟩
    · refine Eq.trans ?_ (before.outpoint b hb)
      unfold storeLE
      refine ite_eq_right ?_
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
      omega
    · rw [show readLE _ (c.input q + 48) 8 = _ from kept 48 8 (by decide),
        show readLE _ (c.input q + 56) 8 = _ from kept 56 8 (by decide)]
      exact before.full
    exact cleared_word _ _
  output q hq := (rows.output q hq).after fun b hb =>
    ((sequenceEdit_local (c := c) (i := i)).array room.fitsIn le_rfl).byte
      (.single ((row_clear room.apart.flip hq).flip)) hb

end BtcLean.Impl.ISA.Spend.Signing
