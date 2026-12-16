import BtcLean.Impl.ISA.RV64.ExecuteWireOutputSave

/-!
  # Eight measured bytes of an RV64 amount

  Checked claims:
  * Each stored byte comes from its own shift of the original word.
  * The original word is recovered in the scratch area.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The measured serializer emits eight bytes from low to high. -/
def amountBytes (m : Memory) (ptr v : Word) : Memory :=
  let m := storeLE 1 m ptr v
  let m := storeLE 1 m (ptr + 1) (v >>> 8)
  let m := storeLE 1 m (ptr + 2) (v >>> 16)
  let m := storeLE 1 m (ptr + 3) (v >>> 24)
  let m := storeLE 1 m (ptr + 4) (v >>> 32)
  let m := storeLE 1 m (ptr + 5) (v >>> 40)
  let m := storeLE 1 m (ptr + 6) (v >>> 48)
  let m := storeLE 1 m (ptr + 7) (v >>> 56)
  m

/-- The eight stores fit the entire byte allocation. -/
theorem amountBytes_frame (ptr v : Word) :
    Scan.Framed m (amountBytes m ptr v) ptr 8 := by
  unfold amountBytes
  iterate 7 apply Scan.Framed.write (by decide)
  intro a n gap
  exact DisjointRead.read_store (fun i hi => Nat.le_trans (by decide) (gap i hi)) _ _

/-- The eight individual bytes read back as the exact amount. -/
theorem amountBytes_read (m : Memory) (ptr v : Word) :
    readLE (amountBytes m ptr v) ptr 8 = v := by
  have off (a b : Word) : ptr + a - (ptr + b) = a - b := by
    rw [← BitVec.sub_sub, BitVec.add_comm ptr, BitVec.add_sub_cancel]
  have start (a : Word) : ptr + a - ptr = a := by
    rw [BitVec.add_comm ptr, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [amountBytes, readLE, storeLE, off, start, ↓reduceIte]
  bv_decide

end BtcLean.Impl.ISA.RV64.Execute
