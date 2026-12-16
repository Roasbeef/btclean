import BtcLean.Impl.ISA.RV64.ExecuteCompactTest

/-!
  # The measured RV64 CompactSize scratch stores

  Checked claims:
  * The byte and FD arms touch only the first three bytes.
  * The final two stores in the FD arm encode exactly the source halfword.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The FD arm writes its marker and then the two little-endian bytes.
The two shifts discard the high bits of the original count. -/
def compactFD (m : Memory) (base value : Word) : Memory :=
  let m := storeLE 1 m base (-3)
  let m := storeLE 1 m (base + 1) value
  storeLE 1 m (base + 2) ((value <<< 48) >>> 56)

/-- The short arm stores one byte. The other arm uses the FD form. -/
def compactBytes (m : Memory) (base value : Word) : Memory :=
  if value.toNat < 253 then storeLE 1 m base value else compactFD m base value

/-- Both cases leave every disjoint read outside the scratch area unchanged. -/
theorem compactBytes_frame (base value : Word) :
    Scan.Framed m (compactBytes m base value) base 8 := by
  unfold compactBytes
  split
  · exact fun _ _ gap => DisjointRead.read_store (fun i hi => Nat.le_trans (by decide)
      (gap i hi)) _ _
  unfold compactFD
  iterate 2 apply Scan.Framed.write (by decide)
  exact fun _ _ gap => DisjointRead.read_store (fun i hi => Nat.le_trans (by decide)
    (gap i hi)) _ _

/-- The measured marker, low byte and high byte supply the original
little-endian halfword even at an unaligned payload address. -/
theorem compactFD_read (m : Memory) (base value : Word) :
    compactFD m base value base = 0xfd ∧
    (readLE (compactFD m base value) (base + 1) 2).truncate 16 = value.truncate 16 := by
  have off (a b : Word) : base + a - (base + b) = a - b := by
    rw [← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel]
  have neg (a : Word) : base - (base + a) = -a := by rw [← BitVec.sub_sub, BitVec.sub_self]; simp
  simp (config := { decide := true }) only [compactFD, readLE, storeLE, BitVec.add_assoc,
    BitVec.reduceAdd, off, neg, BitVec.sub_self, ↓reduceIte]
  bv_decide

end BtcLean.Impl.ISA.RV64.Execute
