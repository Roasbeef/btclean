import BtcLean.Impl.ISA.Core.Copy

/-!
  # Appending a copied payload to a represented script

  Both builders copy signature bytes immediately after a header. A
  complete copy already records which reads were left alone. The two
  intervals are adjacent, so the header survives the entire loop.

  Checked claims:
  * The added bytes are disjoint from the preceding header.
  * The combined range contains the header and the original source bytes.
-/

namespace BtcLean.Impl.ISA.Core.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m out : Memory} {src data stop : Word} {header bytes : List UInt8}

/-- Writing the tail of a bounded interval preserves every byte
of its preceding header. -/
theorem afterHeader (data : Word) {n k : Nat} (bound : n + k < 2 ^ 31) :
    DisjointRead (data + word n) k data n := by
  intro i hi
  rw [← BitVec.sub_sub, BitVec.add_comm data, BitVec.add_sub_cancel]
  simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A complete copy at the end of a header gives the concatenation
of that header and the original source as a single script range. -/
theorem Prefix.appendRange
    (h : Prefix m out src (data + word header.length) bytes.length bytes.length)
    (head : ScriptRange m data (data + word header.length) header)
    (source : ScriptRange m src stop bytes)
    (fits : data.toNat + (header ++ bytes).length < 2 ^ 64)
    (bound : (header ++ bytes).length < 2 ^ 31) :
    ScriptRange out data (data + word (header ++ bytes).length) (header ++ bytes) := by
  refine ⟨?_, bound, ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (header ++ bytes).length < 2 ^ 64), Nat.mod_eq_of_lt fits]
  intro i hi
  by_cases early : i < header.length
  · rw [h.1.byte (afterHeader data (by simpa using bound)) early, head.contents i early,
      List.getElem_append_left early]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
  have lt : j < bytes.length := by simpa using hi
  rw [show word (header.length + j) = word header.length + word j from BitVec.ofNat_add _ _,
    ← BitVec.add_assoc, h.2 j lt, source.contents j lt]
  simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

end BtcLean.Impl.ISA.Core.Copy
