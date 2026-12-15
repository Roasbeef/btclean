import BtcLean.Impl.ISA.X86.ExecuteSigningMode

/-!
  # The output-count branch in calcSignatureHash

  Checked claims:
  * The comparison uses the count stored in the transaction's output slice.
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

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The signed comparison against the live transaction output count
selects the exceptional branch exactly when the input has no paired output. -/
theorem signingCount {n i : Nat}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (read : UserSpan p.readable (r 6 + 40) 8)
    (count : readLE m (r 6 + 40) 8 = word n) (index : r 8 = word i)
    (small : n < 2 ^ 63) (bound : i < 2 ^ 63) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 69, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + (if n ≤ i then 75 else 107) ∧
      t.mem = m ∧ t.regs = r ∧ t.fsBase = fs) := by
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨read, ?_⟩
  rw [count, index, word_signed small, word_signed bound]
  by_cases missing : n ≤ i
  · rw [ite_eq_right (by simp; omega)]
    simp only [ite_eq_left missing]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_left (by simp; omega)]
  simp only [ite_eq_right missing]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
