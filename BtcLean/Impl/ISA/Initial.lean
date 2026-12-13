import BtcLean.Impl.ISA.Success

/-!
  # The scanner's initial tokenizer

  The stack writes must create the exact slice and also preserve
  the original script, the linked images and all live table bytes.

  Checked claims:
  * Writes inside the frame preserve disjoint reads, code and tables.
  * A fresh tokenizer in a disjoint frame represents the script at zero.
-/

namespace BtcLean.Impl.ISA.Scan

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer

/-- Every read disjoint from the specified frame keeps its entry value. -/
def Framed (before after : Memory) (sp : Word) (size : Nat) : Prop :=
  ∀ (a : Word) (n : Nat), DisjointRead sp size a n → readLE after a n = readLE before a n

variable {m heap : Memory} {sp tok data slot base hits flag : Word} {size cap : Nat}
  {bytes : List UInt8}

/-- Writing inside the frame preserves the same disjoint reads. -/
theorem Framed.write {off v : Word} {width : Nat} (fits : off.toNat + width ≤ size)
    (prev : Framed m heap sp size) :
    Framed m (storeLE width heap (sp + off) v) sp size := by
  intro a n apart
  have safe := apart.storeField off.toNat width fits
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at safe
  exact (safe.read_store _ _).trans (prev a n apart)

/-- Every byte outside the frame retains its value. -/
theorem Framed.byte (framed : Framed m heap sp size) {a : Word} {n i : Nat}
    (apart : DisjointRead sp size a n) (lt : i < n) :
    heap (a + word i) = m (a + word i) := by
  have eq := framed _ _ (apart.field i 1 (by omega))
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- Code outside the frame remains mapped. -/
theorem Framed.mapped (framed : Framed m heap sp size) {addr : Word} {code : Array (BitVec 8)}
    (safe : DisjointRead sp size addr code.size) (image : Text.Mapped addr code m) :
    Text.Mapped addr code heap := fun i hi => (framed.byte safe hi).trans (image i hi)

/-- The initialized opcode and OP_SUCCESS tables survive stack initialization. -/
theorem Framed.tables (framed : Framed m heap sp size)
    (safe : OutsideTables sp size data bytes.length slot base hits)
    (live : LiveTables m slot base hits) : LiveTables heap slot base hits := by
  refine ⟨(framed _ _ safe.2.1).trans live.1, ?_⟩
  intro op
  obtain ⟨opVal, width, succ⟩ := live.2 op
  have eq : op.toBitVec.zeroExtend 64 = word op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [word]
  refine ⟨?_, (framed _ _ (safe.width op)).trans width, ?_⟩
  · have small := op.toNat_lt
    have same := framed.byte safe.2.2.1 (show op.toNat * 32 < 256 * 32 by omega)
    rw [record, eq] at opVal ⊢
    rw [word, BitVec.ofNat_mul] at same
    exact same.trans opVal
  · rw [eq] at succ ⊢
    exact (framed.byte safe.2.2.2 op.toNat_lt).trans succ

/-- The slice fields, cursor, initial ordinal and both words of the error
interface in the scanner's newly allocated tokenizer. -/
def Fresh (heap : Memory) (tok data len cap : Word) : Prop :=
  readLE heap tok 8 = data ∧ readLE heap (tok + 8) 8 = len ∧ readLE heap (tok + 16) 8 = cap ∧
  readLE heap (tok + 28) 4 = 0 ∧ (readLE heap (tok + 32) 4).truncate 32 = -1 ∧
  readLE heap (tok + 72) 8 = 0 ∧ readLE heap (tok + 80) 8 = 0

/-- An initialized tokenizer in a disjoint scanner frame represents the
original script at position zero. -/
theorem Fresh.input (fresh : Fresh heap tok data (word bytes.length) (word cap))
    (framed : Framed m heap sp size)
    (safe : OutsideTables sp size data bytes.length slot base hits)
    (off : DisjointRead sp size flag 4) (disabled : readLE m flag 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (live : LiveTables m slot base hits) :
    Input heap tok data slot base hits flag bytes 0 cap := by
  obtain ⟨ptr, len, capacity, cursor, _, clear, _⟩ := fresh
  exact ⟨⟨ptr, len, by rw [cursor]; rfl, fun i hi => (framed.byte safe.1 hi).trans (contents i hi)⟩,
    framed.tables safe live, capacity, clear, (framed _ _ off).trans disabled⟩

/-- A cleared eight-byte field has a zero cursor in its high half. -/
theorem high_zero (heap : Memory) (sp : Word) :
    readLE (storeLE 8 heap sp 0) (sp + 4) 4 = 0 := by
  have addr (i : Nat) : sp + 4 + BitVec.ofNat 64 i - sp = 4 + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]

/-- Reading back an eight-byte scanner store recovers the whole word. -/
theorem read_eight (m : Memory) (a v : Word) : readLE (storeLE 8 m a v) a 8 = v :=
  readLE_store64 ..

end BtcLean.Impl.ISA.Scan
