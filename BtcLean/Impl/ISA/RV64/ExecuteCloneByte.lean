import BtcLean.Impl.ISA.RV64.ExecuteCloneWords

/-!
  # Byte provenance of copied transaction records

  Checked claims:
  * Disjoint full-word transfers carry every source byte, including padding.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

private theorem lane (m : Memory) (a : Word) (i : Fin 8) :
    ((readLE m a 8) >>> (8 * i.val)).truncate 8 = m (a + word i.val) := by
  obtain ⟨i, hi⟩ := i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases i <;> interval_cases j <;> simp [readLE, word]

/-- Each byte in the copied record comes from the same offset of the original record. -/
theorem copiedByte {src dst : Word} {n j : Nat} (fit : n ≤ 36)
    (away : DisjointRead dst (8 * n) src (8 * n)) (lt : j < 8 * n) :
    copyVerifier m src dst n (dst + word j) = m (src + word j) := by
  let b : Fin 8 := ⟨j % 8, by omega⟩
  have addr : word (8 * (j / 8)) + word b.val = word j := by
    rw [word, word, ← BitVec.ofNat_add, show 8 * (j / 8) + b.val = j by dsimp [b]; omega]
  have eq := congrArg (fun v : Word => (v >>> (8 * b.val)).truncate 8)
    (copyVerifier_slot m n fit away (j / 8) (by omega))
  rw [lane _ _ b, lane _ _ b, BitVec.add_assoc, BitVec.add_assoc src, addr] at eq
  exact eq

end BtcLean.Impl.ISA.RV64.Execute
