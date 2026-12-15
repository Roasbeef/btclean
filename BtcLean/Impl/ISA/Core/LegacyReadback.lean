import BtcLean.Impl.ISA.Core.LegacyBody
import BtcLean.Impl.ISA.Core.LegacyReadbackRecord

/-!
  # Recovering the stripped transaction from Core's vector headers

  A vector's two endpoints determine its length in bytes.
  Dividing by the record stride gives the number of entries,
  including zero for an empty vector. The only arguments of
  the executable reader are memory and a transaction address.

  Checked claims:
  * Each vector reconstructs every record in order.
  * The complete transaction body is uniquely determined by its bytes.
-/

namespace BtcLean.Impl.ISA.Core.Legacy.Readback

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- Read a vector of fixed-width records between the two pointers. -/
def vector {α : Type} (m : Memory) (start stop : Word) (stride : Nat)
    (read : Memory → Word → α) : CountedList α :=
  ⟨List.ofFn fun j : Fin ((stop.toNat - start.toNat) / stride) =>
      read m (entry start stride j.val), by
    rw [List.length_ofFn]
    exact lt_of_le_of_lt ((Nat.div_le_self ..).trans (Nat.sub_le ..)) stop.isLt⟩

/-- Read both vectors, the version and the lock time from a transaction address. -/
def body (m : Memory) (p : Word) : TxBody :=
  ⟨UInt32.ofBitVec ((readLE m (p + 48) 4).truncate 32),
   vector m (readLE m p 8) (readLE m (p + 8) 8) 104 input,
   vector m (readLE m (p + 24) 8) (readLE m (p + 32) 8) 40 output,
   UInt32.ofBitVec ((readLE m (p + 52) 4).truncate 32)⟩

variable {m : Memory} {tx : TxBody}

/-- Exact byte bounds and correct indexed reads determine the entire
vector, including its count. -/
theorem readVector {α : Type} {start stop : Word} {stride : Nat} {xs : CountedList α}
    {read : Memory → Word → α} (positive : 0 < stride)
    (size : stop.toNat = start.toNat + stride * xs.val.length)
    (record : ∀ j (hj : j < xs.val.length), read m (entry start stride j) = xs.val[j]) :
    vector m start stop stride read = xs := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp only [vector, List.length_ofFn, size, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ positive]
  intro j _ hj
  simp only [vector, List.getElem_ofFn, record j hj]

/-- Reading the transaction named by the Core header recovers the
original body, including all scripts and every unselected record. -/
theorem readBody (view : BodyAt m tx) (limits : Spend.TxLimits tx) :
    body m transaction = tx := by
  obtain ⟨ins, outs⟩ := view.toHeaderAt.sizes limits
  have inputs : vector m (readLE m transaction 8) (readLE m (transaction + 8) 8) 104 input =
      tx.inputs := by
    apply readVector (by decide) ins
    intro j hj
    obtain ⟨record, bytes⟩ := view.input j hj
    rw [view.inputStart]
    exact readInput record bytes
  have outputs : vector m (readLE m (transaction + 24) 8) (readLE m (transaction + 32) 8)
      40 output = tx.outputs := by
    apply readVector (by decide) outs
    intro j hj
    obtain ⟨record, bytes⟩ := view.output j hj
    rw [view.outputStart]
    exact readOutput record bytes
  rw [body, inputs, outputs, view.version, view.lockTime]
  simp

/-- Two bounded transaction bodies represented in the same Core
memory at the fixed header address coincide. -/
theorem unique {other : TxBody} (view : BodyAt m tx) (limits : Spend.TxLimits tx)
    (also : BodyAt m other) (bounds : Spend.TxLimits other) : tx = other :=
  (readBody view limits).symm.trans (readBody also bounds)

end BtcLean.Impl.ISA.Core.Legacy.Readback
