import BtcLean.Impl.ISA.OneByte
import BtcLean.Impl.ISA.RuntimeData

/-!
  # Tokenizer state protected during a write barrier

  Checked claims:
  * Preserving the receiver, backing slice and tables preserves the
    represented cursor and all the live opcode metadata.
  * Advancing the cursor, keeping those bytes across a barrier and
    publishing the new opcode gives the width-one result.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView publishOne advanceCursor)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The bytes used to read the current token and the remainder of the script. -/
structure ProtectedInput (protect : Word → Prop) (tok data slot base hits : Word)
    (len : Nat) : Prop where
  /-- The entire tokenizer is protected. -/
  receiver : Span protect tok 88
  /-- The entire backing script is protected. -/
  backing : Span protect data len
  /-- The opcode table pointer is protected. -/
  pointer : Span protect slot 8
  /-- All 256 records are protected. -/
  records : Span protect base (256 * 32)
  /-- All 256 OP_SUCCESS flags are protected. -/
  success : Span protect hits 256

variable {protect : Word → Prop} {tok data slot base hits : Word}
  {m before heap : Memory} {bytes : List UInt8} {pos len : Nat}

/-- All three script fields and every backing byte survive the call. -/
theorem ProtectedInput.view (input : ProtectedInput protect tok data slot base hits bytes.length)
    (keep : Keeps protect m heap) (view : ScriptView m tok data bytes pos) :
    ScriptView heap tok data bytes pos := by
  have ptr := input.receiver.field 0 8 (by decide)
  rw [show tok + BitVec.ofNat 64 0 = tok from BitVec.add_zero _] at ptr
  refine ⟨(keep.read ptr).trans view.basePtr,
    (keep.read (input.receiver.field 8 8 (by decide))).trans view.size, ?_, ?_⟩
  · erw [keep.read (input.receiver.field 28 4 (by decide))]
    exact view.cursor
  · intro i hi
    exact (keep _ (input.backing.2 i hi)).trans (view.contents i hi)

/-- The live opcode records and success flags still hold after a barrier. -/
theorem ProtectedInput.tables (input : ProtectedInput protect tok data slot base hits len)
    (keep : Keeps protect m heap) (live : LiveTables m slot base hits) :
    LiveTables heap slot base hits := by
  refine ⟨(keep.read input.pointer).trans live.1, ?_⟩
  intro op
  obtain ⟨opcode, width, hit⟩ := live.2 op
  have small := op.toNat_lt
  have eq : op.toBitVec.zeroExtend 64 = word op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [word]
  have row : Span protect (record base op) 32 := by
    have h := input.records.field (op.toNat * 32) 32 (by omega)
    rw [record, eq, word]
    rw [BitVec.ofNat_mul] at h
    exact h
  refine ⟨?_, (keep.read (row.field 24 8 (by decide))).trans width, ?_⟩
  · have h := row.2 0 (by decide)
    rw [show record base op + BitVec.ofNat 64 0 = record base op from BitVec.add_zero _] at h
    exact (keep _ h).trans opcode
  · rw [eq] at hit ⊢
    exact (keep _ (input.success.2 _ small)).trans hit

/-- The barrier fits between the cursor store and the common publication
without changing the resulting token or any of the live table reads. -/
theorem ProtectedInput.one (input : ProtectedInput protect tok data slot base hits bytes.length)
    (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (view : ScriptView m tok data bytes pos) (live : LiveTables m slot base hits)
    (safe : OutsideTables tok 88 data bytes.length slot base hits)
    (one : OpcodeTable.width bytes[pos] = 1)
    (ord : (readLE m (tok + 32) 4).truncate 32 =
      (readLE before (tok + 32) 4).truncate 32 + 1)
    (ok : readLE m (tok + 72) 8 = 0)
    (keep : Keeps protect (advanceCursor m tok (word pos)) heap) :
    OneResult before (publishOne heap tok (record base bytes[pos])) tok data slot base hits
      bytes pos bytes[pos] := by
  apply published_result lt (input.view keep (advanceView view safe.1 (by omega)))
    (input.tables keep (live.after (safe.field 28 4 (by decide)) (word pos + 1))) safe one
  · erw [keep.read (input.receiver.field 32 4 (by decide)), advanceCursor,
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact ord
  · erw [keep.read (input.receiver.field 72 8 (by decide)), advanceCursor,
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact ok

/-- The entry spill, ordinal increment and cursor update leave the
overwritten opcode and data pointers available to the barrier. -/
theorem old_pointers {a : Word} (apart : Apart a tok 88) (saved count : Word) :
    let next := advanceCursor (storeLE 4 (store64 m a saved) (tok + 32) count) tok (word pos)
    readLE next (tok + 40) 8 = readLE m (tok + 40) 8 ∧
    readLE next (tok + 48) 8 = readLE m (tok + 48) 8 := by
  dsimp only [advanceCursor]
  constructor
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact read_advanced (apart.field 40 8 (by decide)) (DisjointRead.atOffsets _ (by decide)) _ _ _
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact read_advanced (apart.field 48 8 (by decide)) (DisjointRead.atOffsets _ (by decide)) _ _ _

end BtcLean.Impl.ISA.Tokenizer
