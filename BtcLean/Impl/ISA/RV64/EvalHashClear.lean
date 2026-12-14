import BtcLean.Impl.ISA.RV64.EvalHashContext

/-!
  # RV64 SHA-256 context contents

  The repeated stores only touch the 104-byte context even when
  the rest of the interpreter frame contains live data.

  Checked claims:
  * Each written word reads back as zero.
  * Reads disjoint from the context are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Hash

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)

variable {m : Memory} {sp : Word} {i count : Nat}

/-- Any prefix of the thirteen stores preserves reads outside
the SHA-256 context. -/
theorem clearWords_frame (m : Memory) (sp : Word) (bound : count ≤ 13) :
    Scan.Framed m (clearWords m sp count) (sp + word 1352) 104 := by
  induction count with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    rw [clearWords, show sp + word (1352 + n * 8) = sp + word 1352 + word (n * 8) from by
      rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add]]
    apply Scan.Framed.write _ (ih (by omega))
    simp only [word, BitVec.toNat_ofNat]
    omega

/-- Every word written so far still reads as zero. -/
theorem clearWords_read (bound : count ≤ 13) (hit : i < count) :
    readLE (clearWords m sp count) (sp + word (1352 + i * 8)) 8 = 0 := by
  induction count with
  | zero => omega
  | succ n ih =>
    rw [clearWords]
    by_cases last : i = n
    · subst i
      exact readLE_store64 ..
    have prev := ih (by omega) (by omega)
    rw [store64, DisjointRead.read_field]
    · exact prev
    intro k
    have small : k.val < 8 := k.isLt
    simp only [word, ← BitVec.ofNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

end BtcLean.Impl.ISA.RV64.Eval.Hash
