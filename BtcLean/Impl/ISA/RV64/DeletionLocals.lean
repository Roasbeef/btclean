import BtcLean.Impl.ISA.RV64.DeletionNext

/-!
  # The saved words of the RV64 removal loop

  The loop keeps its output header, cursor, remaining length and removal
  flag in the frame across its calls. This module reads them back after each
  group of stores.

  Checked claims:
  * Each group of stores writes only the locals of the frame.
  * The header survives a copy, a test and a change of the output buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer

variable {p : Permissions} {c : Site} {m heap : Memory} {sp dst flag : Word}
  {size width pos len : Nat} {changed : Bool}

/-- The register value of the removal flag. -/
def bit (changed : Bool) : Word := if changed then 1 else 0

/-- The saved length, capacity and pointer of the output. -/
structure Header (sp dst : Word) (size len : Nat) (m : Memory) : Prop where
  /-- The output length. -/
  len : readLE m (sp + 56) 8 = word len
  /-- The output capacity, which is the script length. -/
  room : readLE m (sp + 64) 8 = word size
  /-- The output pointer. -/
  dst : readLE m (sp + 104) 8 = dst

/-- The header and the words of the current test. -/
structure Locals (sp dst : Word) (size pos len : Nat) (changed : Bool) (m : Memory) : Prop
    extends Header sp dst size len m where
  /-- The removal flag. -/
  flag : readLE m (sp + 55) 1 = bit changed
  /-- The cursor. -/
  cursor : readLE m (sp + 72) 8 = word pos
  /-- The number of bytes after the cursor. -/
  rest : readLE m (sp + 96) 8 = word (size - pos)

private theorem in_locals (m : Memory) (v : Word) {off width : Nat}
    (fits : off + width ≤ 112) :
    Changes [(sp + 8, 112)] m (storeLE width m (sp + BitVec.ofNat 64 (8 + off)) v) :=
  Changes.store (List.mem_singleton_self _) fits
    (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl) m v

/-- The stores before a copy stay in the locals. -/
theorem copySaved_changes :
    Changes [(sp + 8, 112)] m (copySaved m sp dst flag size pos len) :=
  ((((in_locals (off := 47) _ _ (by decide)).trans (in_locals (off := 72) _ _ (by decide))).trans
    (in_locals (off := 56) _ _ (by decide))).trans (in_locals (off := 96) _ _ (by decide))).trans
    (in_locals (off := 48) _ _ (by decide))

/-- The stores before a test stay in the locals. -/
theorem testSaved_changes : Changes [(sp + 8, 112)] m (testSaved m sp flag size pos) :=
  ((in_locals (off := 64) _ _ (by decide)).trans (in_locals (off := 47) _ _ (by decide))).trans
    (in_locals (off := 88) _ _ (by decide))

/-- The stores before the last copy stay in the locals. -/
theorem resultSaved_changes : Changes [(sp + 8, 112)] m (resultSaved m sp dst size len) :=
  ((in_locals (off := 104) _ _ (by decide)).trans (in_locals (off := 88) _ _ (by decide))).trans
    (in_locals (off := 80) _ _ (by decide))

private theorem flag_back (m : Memory) (a : Word) :
    readLE (storeLE 1 m a (bit changed)) a 1 = bit changed := by
  rw [readByte]
  cases changed <;> simp [storeLE, bit]

/-- The words read back after the stores of a copy. -/
theorem copySaved_slots : Header sp dst size len (copySaved m sp dst (bit changed) size pos len) ∧
    readLE (copySaved m sp dst (bit changed) size pos len) (sp + 80) 8 = word pos ∧
    readLE (copySaved m sp dst (bit changed) size pos len) (sp + 55) 1 = bit changed := by
  unfold copySaved
  refine ⟨⟨Scan.read_eight _ _ _, ?_, ?_⟩, ?_, ?_⟩
  all_goals
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    first | exact Scan.read_eight _ _ _ | exact flag_back _ _

/-- The stores of a test keep the header and save the current state. -/
theorem Header.test (h : Header sp dst size len m) :
    Locals sp dst size pos len changed (testSaved m sp (bit changed) size pos) := by
  unfold testSaved
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, Scan.read_eight _ _ _⟩
  all_goals
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    first | exact h.len | exact h.room | exact h.dst | exact Scan.read_eight _ _ _ |
      exact flag_back _ _

/-- The words of the result slice after the last stores. -/
theorem resultSaved_slots :
    readLE (resultSaved m sp dst size len) (sp + 112) 8 = dst ∧
    readLE (resultSaved m sp dst size len) (sp + 88) 8 = word len ∧
    readLE (resultSaved m sp dst size len) (sp + 96) 8 = word size := by
  unfold resultSaved
  refine ⟨?_, Scan.read_eight _ _ _, ?_⟩
  all_goals
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _

/-- The buffer lies outside every word of the frame. -/
theorem Fits.outside (fits : Fits p c size width) (off n : Nat) (inside : off + n ≤ 168) :
    Clear [(c.dst, size)] (c.sp + BitVec.ofNat 64 off) n := by
  have gap := fits.buffer.field (8 + off) n (by omega)
  rw [BitVec.ofNat_add, show c.sp - 8 + (BitVec.ofNat 64 8 + BitVec.ofNat 64 off) =
    c.sp + BitVec.ofNat 64 off by
      rw [← BitVec.add_assoc]
      exact congrArg (· + BitVec.ofNat 64 off) (BitVec.sub_add_cancel _ 8)] at gap
  exact .single gap

/-- A change of the output buffer keeps the header. -/
theorem Header.output (h : Header c.sp c.dst size len m) (fits : Fits p c size width)
    (writes : Changes [(c.dst, size)] m heap) : Header c.sp c.dst size len heap :=
  ⟨(writes.read (fits.outside 56 8 (by decide))).trans h.len,
    (writes.read (fits.outside 64 8 (by decide))).trans h.room,
    (writes.read (fits.outside 104 8 (by decide))).trans h.dst⟩

end BtcLean.Impl.ISA.RV64.Deletion
