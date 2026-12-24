import BtcLean.Impl.ISA.Spend.TablePass

/-!
  # A finished array of copied records

  The two loops of shallowCopyTx finish an array of records and a table of
  pointers to them. Later steps of the routine leave both alone.

  Checked claims:
  * A finished array stays finished while its bytes stay the same.
-/

namespace BtcLean.Impl.ISA.Spend.TableCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A finished array: every record is a copy of an original at the entry, and
every pointer leads to its record. -/
structure Copied (c : TableCopy) (m heap : Memory) : Prop where
  /-- The records. -/
  bytes : ∀ q < c.size, ∀ b < c.width, heap (c.row q + word b) = m (c.src q + word b)
  /-- The pointers. -/
  slots : ∀ q < c.size, readLE heap (c.slot q) 8 = c.row q

/-- A finished array stays finished while its bytes stay the same. -/
theorem Copied.after {c : TableCopy} {m heap out : Memory} (copied : c.Copied m heap)
    (rows : ∀ i < c.width * c.size, out (c.rows + word i) = heap (c.rows + word i))
    (table : ∀ i < 8 * c.size, out (c.table + word i) = heap (c.table + word i)) :
    c.Copied m out where
  bytes q hq b hb := by
    refine Eq.trans ?_ (copied.bytes q hq b hb)
    have inside : c.width * q + b < c.width * c.size := by
      have := Nat.mul_le_mul_left c.width (Nat.succ_le_of_lt hq)
      rw [Nat.mul_succ] at this
      omega
    have eq := rows _ inside
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at eq
  slots q hq := (read_same table (by omega)).trans (copied.slots q hq)

end BtcLean.Impl.ISA.Spend.TableCopy
