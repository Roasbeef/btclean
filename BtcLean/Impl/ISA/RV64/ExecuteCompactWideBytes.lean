import BtcLean.Impl.ISA.RV64.ExecuteSerializerVersionCall
import BtcLean.Impl.ISA.RV64.ExecuteCompactArgument

/-!
  # The RV64 FE marker and payload

  Checked claims:
  * The measured FE and little-endian stores fit in the eight-byte scratch area.
  * Their five-byte slice gives the independent CompactSize encoding.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The FE marker precedes the same four byte stores used for a version. -/
def compactFE (m : Memory) (base value : Word) : Memory :=
  versionBytes (storeLE 1 m base (-2)) (base + 1) (value.truncate 32)

/-- All five stores fit within the original scratch allocation. -/
theorem compactFE_frame (base value : Word) :
    Scan.Framed m (compactFE m base value) base 8 := by
  intro a n gap
  have held : Scan.Framed (storeLE 1 m base (-2)) (compactFE m base value) (base + 1) 4 :=
    versionBytes_frame _ _
  rw [held a n (gap.storeField 1 4 (by decide))]
  exact DisjointRead.read_store (fun i hi => Nat.le_trans (by decide) (gap i hi)) _ _

/-- The four unaligned payload bytes leave the marker unchanged. -/
theorem compactFE_tag (m : Memory) (base value : Word) :
    compactFE m base value base = 0xfe := by
  have neg (a : Word) : base - (base + a) = -a := by rw [← BitVec.sub_sub, BitVec.sub_self]; simp
  simp (config := { decide := true }) only [compactFE, versionBytes, storeLE, BitVec.add_assoc,
    BitVec.reduceAdd, neg, BitVec.sub_self, ↓reduceIte]

/-- The SHA argument is the exact five-byte encoding of the measured count. -/
theorem compactWideArgument (m : Memory) (base : Word) {n : Nat}
    (lo : 2 ^ 16 ≤ n) (hi : n < 2 ^ 32) :
    ShaReply.argument (compactFE m base (word n)) base 5 =
      CompactSize.encode (UInt64.ofNat n) :=
  SerializerCompact.wide lo hi (compactFE_tag _ _ _) (versionBytes_read _ _ _)

/-- The entire FE payload occupies five bytes. -/
theorem compactWide_length {n : Nat} (lo : 2 ^ 16 ≤ n) (hi : n < 2 ^ 32) :
    (CompactSize.encode (UInt64.ofNat n)).length = 5 := by
  rw [← compactWideArgument (fun _ => 0) 0 lo hi, ShaReply.argument, List.length_ofFn]
  rfl

end BtcLean.Impl.ISA.RV64.Execute
