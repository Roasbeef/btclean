import BtcLean.Impl.ISA.Core.VectorFrame

/-!
  # Preserving an unallocated vector in the token reader

  An initially unallocated output with an empty result has three
  zero words both before and after the call. Its header can therefore
  be included in the caller's protected reads.

  Checked claims:
  * The two empty headers agree byte for byte.
  * Only the reader frame, cursor and opcode remain outside the
    preservation guarantee for an empty result.
-/

namespace BtcLean.Impl.ISA.Core.Output

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

variable {w : Area} {before after m : Memory} {size : Nat} {vec x a : Word}

private theorem zeroByte (zero : readLE m a 8 = 0) (atByte : (x - a).toNat < 8) :
    m x = 0 := by
  have addr : x = a + word (x - a).toNat := by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  conv => lhs; arg 1; rw [addr]
  generalize (x - a).toNat = i at atByte ⊢
  simp only [readLE] at zero
  unfold word
  interval_cases i <;> bv_decide

/-- A header of three null pointers contains only zero bytes. -/
theorem Header.zeroByte (h : Header m vec 0 0 0) (inside : (x - vec).toNat < 24) :
    m x = 0 := by
  by_cases low : (x - vec).toNat < 8
  · exact Output.zeroByte h.1 low
  by_cases mid : (x - vec).toNat < 16
  · apply Output.zeroByte h.2.1
    rw [← BitVec.sub_sub, BitVec.toNat_sub_of_le (show (8 : Word) ≤ x - vec from
      (show (8 : Word).toNat ≤ (x - vec).toNat from Nat.le_of_not_lt low))]
    change (x - vec).toNat - 8 < 8
    omega
  apply Output.zeroByte h.2.2
  rw [← BitVec.sub_sub, BitVec.toNat_sub_of_le (show (16 : Word) ≤ x - vec from
    (show (16 : Word).toNat ≤ (x - vec).toNat from Nat.le_of_not_lt mid))]
  change (x - vec).toNat - 16 < 8
  omega

/-- When the unallocated output stays empty, every read outside the
frame and both output references has its original value. -/
theorem Preserved.empty (keep : Preserved w size vec 0 0 before after)
    (old : Header before vec 0 0 0) (new : Header after vec 0 0 0) :
    w.Preserved size before after := by
  intro a n safe
  induction n with
  | zero => rfl
  | succ i ih =>
    have prefixSafe : w.Clear size a i := by
      simpa using (show w.Clear size (a + word 0) i from
        ⟨safe.1.field 0 i (by omega), safe.2.1.field 0 i (by omega),
          safe.2.2.field 0 i (by omega)⟩)
    have byte : after (a + word i) = before (a + word i) := by
      by_cases inside : (a + word i - vec).toNat < 24
      · exact (new.zeroByte inside).trans (old.zeroByte inside).symm
      have outside : DisjointRead vec 24 (a + word i) 1 := by
        intro j hj
        have : j = 0 := by omega
        subst j
        simpa using Nat.le_of_not_lt inside
      have same := keep (a + word i) 1
        ⟨⟨safe.1.field i 1 (by omega), safe.2.1.field i 1 (by omega),
          safe.2.2.field i 1 (by omega)⟩, outside, fun _ _ => Nat.zero_le _⟩
      rw [readByte, readByte] at same
      simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
    rw [readLE, readLE, ih prefixSafe, show after (a + BitVec.ofNat 64 i) = _ from byte]

end BtcLean.Impl.ISA.Core.Output
