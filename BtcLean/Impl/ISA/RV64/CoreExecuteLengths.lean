import BtcLean.Impl.ISA.RV64.CoreExecuteCopy
import BtcLean.Impl.ISA.RV64.CoreExecuteLeaveCode

/-!
  # The length limit for witness items on RV64

  ExecuteWitnessScript does not run a script if an item has more than 520
  bytes.

  Checked claims:
  * The loop finds out whether all items are short enough.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (headRegs)
open CoreSpend hiding Linked

variable {p : Permissions} {m : Memory} {C : ExecuteCall} {out : Word} {r : Nat → Word}
  {rows : List StackRow} {i left : Nat}

/-- The items from the present one on are measured. -/
theorem lengths (linked : Linked p m)
    (hold : Regs (C.measuring out (out + word (24 * i)) (out + word (24 * rows.length))) r)
    (few : rows.length ≤ 4000000)
    (items : ∀ i (lt : i < rows.length), RowNow p.readable m (out + word (24 * i)) rows[i])
    (count : i + (left + 1) = rows.length) :
    CheckedArrives p ⟨executeEntry + 250, r, m⟩ fun t =>
      t.pc = executeEntry + (if ∀ row ∈ rows.drop i, row.bytes.length ≤ 520 then 494 else 260) ∧
      Regs (C.holding out (out + word (24 * rows.length))) t.regs ∧ t.mem = m := by
  induction left generalizing i r with
  | zero =>
    have item := items i (by omega)
    obtain ⟨t, path, same, rest⟩ := checkRow linked hold item.read item.even
      item.first item.last item.small
    have last : rows.drop i = [rows[i]] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    have ends : out + word (24 * rows.length) = out + word (24 * i) + 24#64 := by
      rw [nextRow]
      congr 3
      omega
    rw [last]
    simp only [List.forall_mem_singleton]
    by_cases short : rows[i].bytes.length ≤ 520
    · simp only [short, ends, ↓reduceIte] at rest ⊢
      exact ⟨t, path, rest.1, headRegs rest.2, same⟩
    · simp only [short, ↓reduceIte] at rest ⊢
      exact ⟨t, path, rest.1, rest.2, same⟩
  | succ left hyp =>
    have item := items i (by omega)
    obtain ⟨t, path, same, rest⟩ := checkRow linked hold item.read item.even
      item.first item.last item.small
    have ends : ¬out + word (24 * rows.length) = out + word (24 * i) + 24#64 := by
      rw [nextRow, BitVec.add_right_inj, ← BitVec.toNat_inj, X86.Counts.value (by omega),
        X86.Counts.value (by omega)]
      omega
    rw [List.drop_eq_getElem_cons (by omega)]
    simp only [List.forall_mem_cons]
    by_cases short : rows[i].bytes.length ≤ 520
    · simp only [short, ends, ↓reduceIte] at rest
      simp only [short, true_and]
      obtain ⟨pc, regs⟩ := rest
      obtain ⟨pcT, rT, mT⟩ := t
      dsimp only at *
      subst pc same
      rw [nextRow] at regs
      obtain ⟨v, path', rest⟩ := hyp (i := i + 1) regs (by omega)
      exact ⟨v, path.trans path', rest⟩
    · simp only [short, false_and, ↓reduceIte] at rest ⊢
      exact ⟨t, path, rest.1, rest.2, same⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
