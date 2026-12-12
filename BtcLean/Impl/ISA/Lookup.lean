import BtcLean.Impl.ISA.TokenizerTables
import BtcLean.Impl.Btcd.RiscV.TokenizerLookup

/-!
  # Lookup after the tokenizer's first two writes

  Both Go builds save a register and write the next opcode ordinal
  before selecting the record. Only the stack location differs.

  Checked claims:
  * The represented signed cursor and the unsigned bounds check agree
    with an in-range list index.
  * The two writes preserve the script and all table reads when the
    stack slot and receiver are disjoint from the immutable inputs.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)

/-- Extending the represented signed cursor gives its nonnegative Go slice index. -/
theorem cursor_eq {m : Memory} {tok data : Word} {bytes : List UInt8} {pos : Nat}
    (view : ScriptView m tok data bytes pos) :
    ((readLE m (tok + 28) 4).truncate 32).signExtend 64 = BitVec.ofNat 64 pos := by
  have h : ((readLE m (tok + 28) 4).truncate 32).toInt = (pos : Int) := view.cursor
  rw [BitVec.signExtend, h, BitVec.ofInt_natCast]

/-- An in-range list index passes the machine's unsigned bounds check. -/
theorem in_bounds {size pos : Nat} (lt : pos < size) (fit : size < 2 ^ 64) :
    (BitVec.ofNat 64 pos).toNat < (BitVec.ofNat 64 size).toNat := by
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt (lt_trans lt fit)]

/-- The zero-extended opcode times the fork record size is the displacement
computed by shifting left by five. -/
theorem scale (op : UInt8) :
    (op.toBitVec.zeroExtend 64 <<< 5) = op.toBitVec.zeroExtend 64 * 32 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- A write to this region misses the backing bytes and the three areas
that supply opcode metadata after package initialization. -/
def OutsideTables (a : Word) (n : Nat) (data : Word) (len : Nat)
    (slot base hits : Word) : Prop :=
  DisjointRead a n data len ∧ DisjointRead a n slot 8 ∧ DisjointRead a n base (256 * 32) ∧
  DisjointRead a n hits 256

/-- A field of a disjoint region also misses the script and tables. -/
theorem OutsideTables.field {a data slot base hits : Word} {n len : Nat}
    (safe : OutsideTables a n data len slot base hits) (off width : Nat) (fits : off + width ≤ n) :
    OutsideTables (a + BitVec.ofNat 64 off) width data len slot base hits :=
  ⟨safe.1.storeField off width fits, safe.2.1.storeField off width fits,
    safe.2.2.1.storeField off width fits, safe.2.2.2.storeField off width fits⟩

private theorem byte_after {a b : Word} {n len i : Nat} (apart : DisjointRead a n b len)
    (hi : i < len) (m : Memory) (v : Word) :
    storeLE n m a v (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i) :=
  ite_eq_right (Nat.not_lt.mpr (apart i hi))

private theorem indexWord (op : UInt8) :
    op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem recordOffset (op : UInt8) :
    op.toBitVec.zeroExtend 64 * 32 = BitVec.ofNat 64 (op.toNat * 32) := by
  rw [BitVec.ofNat_mul, indexWord]
  rfl

/-- The live slot, all 256 records and all 256 OP_SUCCESS bytes are preserved
by any write disjoint from the table regions. -/
theorem LiveTables.after {m : Memory} {slot base hits a data : Word} {n len : Nat}
    (live : LiveTables m slot base hits) (safe : OutsideTables a n data len slot base hits)
    (v : Word) : LiveTables (storeLE n m a v) slot base hits := by
  refine ⟨(safe.2.1.read_store m v).trans live.1, ?_⟩
  intro op
  obtain ⟨opcode, width, hit⟩ := live.2 op
  have bound := op.toNat_lt
  have field : DisjointRead a n (record base op) 32 := by
    rw [record, recordOffset]
    exact safe.2.2.1.field (op.toNat * 32) 32 (by omega)
  have first := byte_after safe.2.2.1 (i := op.toNat * 32) (by omega) m v
  have same : storeLE n m a v (record base op) = m (record base op) := by
    rw [record, recordOffset]
    exact first
  refine ⟨same.trans opcode, ((field.field 24 8 (by decide)).read_store m v).trans width, ?_⟩
  rw [indexWord] at hit ⊢
  exact (byte_after safe.2.2.2 bound m v).trans hit

/-- Preserving the slice header, cursor and backing bytes preserves the represented script. -/
theorem view_after {m : Memory} {tok data a : Word} {bytes : List UInt8} {pos n : Nat}
    (view : ScriptView m tok data bytes pos) (header : DisjointRead a n tok 32)
    (script : DisjointRead a n data bytes.length) (v : Word) :
    ScriptView (storeLE n m a v) tok data bytes pos := by
  have ptr : DisjointRead a n tok 8 := fun i hi => header i (by omega)
  refine ⟨(ptr.read_store m v).trans view.basePtr,
    ((header.field 8 8 (by decide)).read_store m v).trans view.size, ?_, ?_⟩
  · have off : DisjointRead a n (tok + 28) 4 := header.field 28 4 (by decide)
    rw [off.read_store]
    exact view.cursor
  · intro i hi
    exact (byte_after script hi m v).trans (view.contents i hi)

/-- The stack spill and ordinal increment leave the lookup inputs intact
when neither can alias the immutable bytes or tables. -/
theorem after_advance {m : Memory} {tok data a slot base hits : Word}
    {bytes : List UInt8} {pos : Nat}
    (view : ScriptView m tok data bytes pos) (live : LiveTables m slot base hits)
    (obj : Apart a tok 88) (spill : OutsideTables a 8 data bytes.length slot base hits)
    (safe : OutsideTables tok 88 data bytes.length slot base hits) (saved ordinal : Word) :
    let m' := storeLE 4 (store64 m a saved) (tok + 32) ordinal
    ScriptView m' tok data bytes pos ∧ LiveTables m' slot base hits := by
  have header : Apart a tok 32 := fun i hi => obj i (by omega)
  have clear : DisjointRead (tok + 32) 4 tok 32 := by
    have step : DisjointRead (tok + 32) 4 (tok + 0#64) 32 :=
      DisjointRead.atOffsets _ (by decide)
    rwa [BitVec.add_zero] at step
  have inc : OutsideTables (tok + 32) 4 data bytes.length slot base hits :=
    safe.field 32 4 (by decide)
  exact ⟨view_after (view_after view header spill.1 saved) clear inc.1 ordinal,
    (live.after spill saved).after inc ordinal⟩

end BtcLean.Impl.ISA.Tokenizer
