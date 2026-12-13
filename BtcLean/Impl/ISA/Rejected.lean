import BtcLean.Impl.ISA.Footprint

/-!
  # The tokenizer after a failed read

  A failed attempt increments the opcode ordinal and sets an error.
  It preserves the cursor, opcode pointer and payload slice header.
  The backing bytes require their own protection.

  Checked claims:
  * Writes disjoint from the tokenizer preserve all its fields.
  * Publishing a boxed error preserves the cursor, opcode pointer,
    payload slice header and updated ordinal.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)

/-- Every field of the 88-byte tokenizer has its original value. -/
def SameReceiver (tok : Word) (m out : Memory) : Prop :=
  ∀ off n : Nat, off + n ≤ 88 →
    readLE out (tok + word off) n = readLE m (tok + word off) n

/-- The ordinal advances while the cursor, opcode pointer and slice
header retain their previous values. -/
def Attempted (tok : Word) (m out : Memory) : Prop :=
  (readLE out (tok + 32) 4).truncate 32 = (readLE m (tok + 32) 4).truncate 32 + 1 ∧
  readLE out (tok + 28) 4 = readLE m (tok + 28) 4 ∧
  readLE out (tok + 40) 8 = readLE m (tok + 40) 8 ∧
  readLE out (tok + 48) 8 = readLE m (tok + 48) 8 ∧
  readLE out (tok + 56) 8 = readLE m (tok + 56) 8 ∧
  readLE out (tok + 64) 8 = readLE m (tok + 64) 8

/-- A failed attempt retains the opcode pointer and payload slice header
and sets a non-nil interface with the boxed description from the string call. -/
def Rejected (protect readable : Word → Prop) (m out : Memory) (tok tab : Word)
    (msg : List (BitVec 8)) : Prop :=
  Attempted tok m out ∧ ∃ obj, HasError out tok tab obj ∧
    PackedError protect readable out obj msg

variable {protect readable : Word → Prop} {tok tab obj a v : Word}
  {m heap tmp out : Memory} {n : Nat} {msg : List (BitVec 8)}

/-- Writing outside the receiver preserves each of its fields. -/
theorem SameReceiver.write (same : SameReceiver tok m heap) (apart : DisjointRead a n tok 88) :
    SameReceiver tok m (storeLE n heap a v) :=
  fun off width fits => ((apart.field off width fits).read_store _ _).trans (same off width fits)

/-- A protected receiver outside the scratch area survives both calls. -/
theorem SameReceiver.across (same : SameReceiver tok m heap)
    (keep : Outside protect a n heap out) (safe : Span protect tok 88)
    (apart : DisjointRead a n tok 88) : SameReceiver tok m out :=
  fun off width fits =>
    (keep _ _ (safe.field off width fits) (apart.field off width fits)).trans (same off width fits)

/-- Saving the caller word outside the tokenizer and incrementing the
ordinal preserves the cursor and the previous opcode and slice. -/
theorem attempted (m : Memory) (tok a saved ordinal : Word) (apart : Apart a tok 88)
    (bump : (readLE (storeLE 4 (store64 m a saved) (tok + 32) ordinal) (tok + 32) 4).truncate 32 =
      (readLE m (tok + 32) 4).truncate 32 + 1) :
    Attempted tok m (storeLE 4 (store64 m a saved) (tok + 32) ordinal) := by
  refine ⟨bump, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  · exact (apart.field 28 4 (by decide)).read_store _ _
  · exact (apart.field 40 8 (by decide)).read_store _ _
  · exact (apart.field 48 8 (by decide)).read_store _ _
  · exact (apart.field 56 8 (by decide)).read_store _ _
  · exact (apart.field 64 8 (by decide)).read_store _ _

/-- The final stores install the error while preserving the updated
ordinal, cursor, opcode pointer and payload slice header. -/
theorem Attempted.reject (advanced : Attempted tok m tmp)
    (same : SameReceiver tok tmp heap) (safe : Span protect tok 88)
    (result : PackedError protect readable heap obj msg)
    (mem : out = setError heap tok tab obj) (value : HasError out tok tab obj) :
    Rejected protect readable m out tok tab msg := by
  subst out
  refine ⟨?_, obj, value, result.publish safe tab⟩
  unfold Attempted setError store64
  simp (disch := decide) only [DisjointRead.read_field]
  erw [same 32 4 (by decide), same 28 4 (by decide), same 40 8 (by decide),
    same 48 8 (by decide), same 56 8 (by decide), same 64 8 (by decide)]
  exact advanced

/-- Once an error interface is present, the next call sees a stopped tokenizer. -/
theorem Rejected.stopped (bad : Rejected protect readable m out tok tab msg) :
    Btcd.RiscV.Tokenizer.Stopped out tok := by
  obtain ⟨_, _, ⟨present, valid, _⟩, _⟩ := bad
  exact .inl (present ▸ valid)

end BtcLean.Impl.ISA.Tokenizer
