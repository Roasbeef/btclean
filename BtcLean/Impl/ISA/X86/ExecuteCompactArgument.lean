import BtcLean.Impl.ISA.X86.ExecuteCompactReturn
import BtcLean.Impl.ISA.SerializerCompact

/-!
  # The wire bytes in the CompactSize buffer

  Checked claims:
  * The stores affect only the scratch slice.
  * Reading the actual count bytes gives the independent CompactSize encoding.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Serialize

/-- The exact one, three and five byte store effects before writer dispatch. -/
def compactBytes (m : Memory) (ptr value : Word) : Memory :=
  if value.toNat < 253 then storeLE 1 m ptr value
  else if value.toNat < 2 ^ 16 then storeLE 2 (storeLE 1 m ptr 253) (ptr + 1) value
  else storeLE 4 (storeLE 1 m ptr 254) (ptr + 1) value

/-- The compact count store leaves all words outside the eight-byte scratch intact. -/
theorem compactBytes_frame (m : Memory) (ptr value : Word) :
    Framed m (compactBytes m ptr value) ptr 8 := by
  have first (v : Word) : Framed m (storeLE 1 m ptr v) ptr 8 := by
    intro a k gap
    have one : DisjointRead ptr 1 a k := by simpa using gap.storeField 0 1 (by decide)
    exact one.read_store _ _
  unfold compactBytes
  split_ifs
  · exact first _
  · exact (first _).write (by decide)
  exact (first _).write (by decide)

private theorem readTwo (m : Memory) (a v : Word) :
    (readLE (storeLE 2 m a v) a 2).truncate 16 = v.truncate 16 := by
  have addr (i : Nat) : (a + BitVec.ofNat 64 i - a) = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

private theorem retains (m : Memory) (a v tag : Word) {width : Nat} (small : width ≤ 4) :
    storeLE width (storeLE 1 m a tag) (a + 1) v a = tag.truncate 8 := by
  simp [storeLE]
  omega

/-- For every unsigned count below 2^32, the selected width reads
exactly its transaction codec bytes, including the marker when present. -/
theorem compactArgument (m : Memory) (ptr : Word) {n : Nat} (bound : n < 2 ^ 32) :
    ShaReply.argument (compactBytes m ptr (word n)) ptr (compactSize (word n)) =
      CompactSize.encode (UInt64.ofNat n) := by
  have same : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [compactBytes, compactSize, same]
  split_ifs with short medium
  · exact SerializerCompact.short short (by simp [storeLE])
  · exact SerializerCompact.medium (Nat.le_of_not_lt short) medium
      (retains _ _ _ _ (by decide)) (readTwo _ _ _)
  exact SerializerCompact.wide (Nat.le_of_not_lt medium) bound
    (retains _ _ _ _ (by decide)) (Btcd.RiscV.readLE_store32 _ _ _)

end BtcLean.Impl.ISA.X86.Execute
