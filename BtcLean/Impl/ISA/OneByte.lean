import BtcLean.Impl.ISA.Lookup
import BtcLean.Impl.Btcd.RiscV.TokenizerOneByte

/-!
  # The heap after a width-one token

  The two fork builds update the same fields of the 88-byte receiver.
  The order agrees even though the x86-64 build clears the length and
  capacity in a single vector store.

  Checked claims:
  * The published token agrees with the Lean reader and advances the
    cursor and ordinal once while preserving the slice and tables.
  * Every read disjoint from the tokenizer survives publication.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32 signedSuccessor publishOne
  publishOne_fields advanceCursor)

set_option maxRecDepth 8192

/-- The writes after width selection advance the cursor, publish the opcode
record and clear all three words of the data slice. -/
def oneMemory (m : Memory) (tok : Word) (pos : Nat) (ptr : Word) : Memory :=
  publishOne (advanceCursor m tok (BitVec.ofNat 64 pos)) tok ptr

/-- Publishing the opcode and clearing the data slice preserves every
read outside the receiver. -/
theorem published_read {tok a : Word} {n : Nat} (safe : DisjointRead tok 88 a n)
    (m : Memory) (ptr : Word) : readLE (publishOne m tok ptr) a n = readLE m a n :=
  ((safe.storeField 48 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 64 8 (by decide)).read_store _ _).trans <|
    ((safe.storeField 56 8 (by decide)).read_store _ _).trans <|
    (safe.storeField 40 8 (by decide)).read_store _ _

/-- These writes preserve every caller read disjoint from the tokenizer. -/
theorem oneMemory_read {tok a : Word} {n : Nat} (safe : DisjointRead tok 88 a n)
    (m : Memory) (pos : Nat) (ptr : Word) :
    readLE (oneMemory m tok pos ptr) a n = readLE m a n :=
  (published_read safe _ ptr).trans ((safe.storeField 28 4 (by decide)).read_store _ _)

/-- The one-byte token, next cursor, ordinal, slice and metadata represented
in a successful return heap. -/
def OneResult (before out : Memory) (tok data slot base hits : Word) (bytes : List UInt8)
    (pos : Nat) (op : UInt8) : Prop :=
  Script.Token.read op (bytes.drop (pos + 1)) = some (⟨op, []⟩, bytes.drop (pos + 1)) ∧
  ScriptView out tok data bytes (pos + 1) ∧ LiveTables out slot base hits ∧
  (readLE out (tok + 32) 4).truncate 32 = (readLE before (tok + 32) 4).truncate 32 + 1 ∧
  readLE out (tok + 40) 8 = record base op ∧ readLE out (tok + 48) 8 = 0 ∧
  readLE out (tok + 56) 8 = 0 ∧ readLE out (tok + 64) 8 = 0 ∧
  readLE out (tok + 72) 8 = 0

/-- The stored cursor denotes the next byte, and the entire backing array
is still readable. -/
theorem advanceView {m : Memory} {tok data : Word} {bytes : List UInt8} {pos : Nat}
    (view : ScriptView m tok data bytes pos)
    (backing : DisjointRead tok 88 data bytes.length) (bound : pos + 1 < 2 ^ 31) :
    ScriptView (advanceCursor m tok (BitVec.ofNat 64 pos)) tok data bytes (pos + 1) := by
  unfold advanceCursor
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ptr := view.basePtr
    have eq := DisjointRead.read_field m tok 28 0 (BitVec.ofNat 64 pos + 1) 4 8 (by decide)
    rw [show tok + 0 = tok from BitVec.add_zero _] at eq
    exact eq.trans ptr
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact view.size
  · rw [signed32, readLE_store32, signedSuccessor _ bound]
  · intro i hi
    have gap := (backing.storeField 28 4 (by decide)) i hi
    exact (ite_eq_right (Nat.not_lt.mpr gap)).trans (view.contents i hi)

/-- After advancing the cursor, publication preserves the new position,
the live tables and the updated ordinal and clears the data slice. -/
theorem published_result {m before : Memory} {tok data slot base hits : Word}
    {bytes : List UInt8} {pos : Nat} (lt : pos < bytes.length)
    (view : ScriptView m tok data bytes (pos + 1)) (live : LiveTables m slot base hits)
    (safe : OutsideTables tok 88 data bytes.length slot base hits)
    (one : OpcodeTable.width bytes[pos] = 1)
    (ord : (readLE m (tok + 32) 4).truncate 32 =
      (readLE before (tok + 32) 4).truncate 32 + 1)
    (ok : readLE m (tok + 72) 8 = 0) :
    OneResult before (publishOne m tok (record base bytes[pos])) tok data slot base hits
      bytes pos bytes[pos] := by
  let ptr := record base bytes[pos]
  obtain ⟨op, data', len, cap, _, ordinal⟩ := publishOne_fields m tok ptr
  refine ⟨OpcodeTable.read_of_width_one _ _ one, ?_, ?_, ?_, op, data', len, cap, ?_⟩
  · have update {heap : Memory} (h : ScriptView heap tok data bytes (pos + 1))
        (off : Nat) (val : Word) (fits : off + 8 ≤ 88)
        (apart : ∀ i : Fin 32, 8 ≤ (0 + BitVec.ofNat 64 i.val - BitVec.ofNat 64 off).toNat) :
        ScriptView (store64 heap (tok + BitVec.ofNat 64 off) val) tok data bytes (pos + 1) := by
      have keep : DisjointRead (tok + BitVec.ofNat 64 off) 8 (tok + 0) 32 :=
        DisjointRead.atOffsets tok apart
      rw [show tok + 0 = tok from BitVec.add_zero _] at keep
      exact view_after h keep (safe.field off 8 fits).1 val
    have saved := update view 40 ptr (by decide) (by decide)
    have len' := update saved 56 0 (by decide) (by decide)
    have cap' := update len' 64 0 (by decide) (by decide)
    exact update cap' 48 0 (by decide) (by decide)
  · exact (((live.after (safe.field 40 8 (by decide))
      ptr).after (safe.field 56 8 (by decide)) 0).after (safe.field 64 8 (by decide)) 0).after
        (safe.field 48 8 (by decide)) 0
  · exact (congrArg (BitVec.truncate 32) ordinal).trans ord
  · dsimp only [publishOne, store64]
    simp (disch := decide) only [DisjointRead.read_field]
    exact ok

/-- Installing a width-one result leaves all 256 records live and represents
the same script one byte further on with a nil data slice. -/
theorem one_result {m before : Memory} {tok data slot base hits : Word}
    {bytes : List UInt8} {pos : Nat} (lt : pos < bytes.length)
    (view : ScriptView m tok data bytes pos) (live : LiveTables m slot base hits)
    (safe : OutsideTables tok 88 data bytes.length slot base hits)
    (bound : bytes.length < 2 ^ 31) (one : OpcodeTable.width bytes[pos] = 1)
    (ord : (readLE m (tok + 32) 4).truncate 32 =
      (readLE before (tok + 32) 4).truncate 32 + 1)
    (ok : readLE m (tok + 72) 8 = 0) :
    OneResult before (oneMemory m tok pos (record base bytes[pos])) tok data slot base hits
      bytes pos bytes[pos] := by
  apply published_result lt (advanceView view safe.1 (by omega))
    (live.after (safe.field 28 4 (by decide)) (BitVec.ofNat 64 pos + 1)) safe one
  · unfold advanceCursor
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact ord
  · unfold advanceCursor
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact ok

/-- A clear error word and in-range represented byte rule out both early stops. -/
theorem active_of_index {m : Memory} {tok data : Word} {bytes : List UInt8} {pos : Nat}
    (view : ScriptView m tok data bytes pos) (lt : pos < bytes.length)
    (bound : bytes.length < 2 ^ 31) (clear : readLE m (tok + 72) 8 = 0) :
    ¬BtcLean.Impl.Btcd.RiscV.Tokenizer.Stopped m tok := by
  have len : signed32 (readLE m (tok + 8) 8) = (bytes.length : Int) := by
    rw [view.size, signed32, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide),
      ← BitVec.ofInt_natCast]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  rintro (bad | past)
  · exact bad clear
  · rw [len, view.cursor] at past
    omega

/-- A read disjoint from the entry spill and ordinal store keeps its original value. -/
theorem read_advanced {a tok b : Word} {n : Nat} (spill : Apart a b n)
    (ord : DisjointRead (tok + 32) 4 b n) (m : Memory) (saved value : Word) :
    readLE (storeLE 4 (store64 m a saved) (tok + 32) value) b n = readLE m b n :=
  (ord.read_store _ _).trans (spill.read_store _ _)

end BtcLean.Impl.ISA.Tokenizer
