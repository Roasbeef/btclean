import BtcLean.Impl.ISA.Core.RowsInput
import BtcLean.Impl.ISA.X86.WitnessScriptCall
import BtcLean.Impl.ISA.X86.WitnessScriptLeaveCode

/-!
  # The length limit for witness items on x86-64

  ExecuteWitnessScript does not run a script if an item has more than 520
  bytes.

  Checked claims:
  * The loop finds out whether all items are short enough.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked

variable {p : Permissions} {m : Memory} {fs sp out : Word} {r : Nat → Word} {f : Flags}
  {rows : List StackRow} {i left : Nat}

/-- The items from the present one on are measured. -/
theorem lengths (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (at_ : r 13 = out + word (24 * i)) (few : rows.length ≤ 8000512)
    (cell : readLE m (sp + 40#64) 8 = out + word (24 * rows.length))
    (items : ∀ i (lt : i < rows.length), RowNow p.readable m (out + word (24 * i)) rows[i])
    (count : i + (left + 1) = rows.length) :
    CheckedArrives p ⟨executeEntry + 374, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + (if ∀ row ∈ rows.drop i, row.bytes.length ≤ 520 then 760 else 390) ∧
      t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 13 → t.regs j = r j) ∧ t.mem = m) := by
  induction left generalizing i r f with
  | zero =>
    have item := items i (by omega)
    obtain ⟨go, t, path, tls, same, rest⟩ := checkRow (f := f) (fs := fs) linked room frame at_
      item.read item.first item.last item.small cell
    have last : rows.drop i = [rows[i]] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    have ends : out + word (24 * rows.length) = out + word (24 * i) + 24#64 := by
      rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, Counts.add]
      congr 2
      omega
    rw [last]
    simp only [List.forall_mem_singleton]
    by_cases short : rows[i].bytes.length ≤ 520
    · simp only [short, ends, ↓reduceIte] at rest ⊢
      exact ⟨go, t, path, rest.1, tls, rest.2.2, same⟩
    · simp only [short, ↓reduceIte] at rest ⊢
      exact ⟨go, t, path, rest.1, tls, fun j n0 _ => rest.2 j n0, same⟩
  | succ left hyp =>
    have item := items i (by omega)
    obtain ⟨go, t, path, tls, same, rest⟩ := checkRow (f := f) (fs := fs) linked room frame at_
      item.read item.first item.last item.small cell
    have ends : ¬out + word (24 * rows.length) = out + word (24 * i) + 24#64 := by
      rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, Counts.add,
        BitVec.add_right_inj, ← BitVec.toNat_inj, Counts.value (by omega), Counts.value (by omega)]
      omega
    rw [List.drop_eq_getElem_cons (by omega)]
    simp only [List.forall_mem_cons]
    by_cases short : rows[i].bytes.length ≤ 520
    · simp only [short, ends, ↓reduceIte] at rest
      simp only [short, true_and]
      obtain ⟨pc, r13, regs⟩ := rest
      obtain ⟨pcT, rT, fT, mT, fsT⟩ := t
      dsimp only at *
      subst pc tls same
      obtain ⟨-, v, path', pc', tls', regs', same'⟩ := hyp (r := rT) (f := fT) (i := i + 1)
        ((regs 5 (by decide) (by decide)).trans frame)
        (r13.trans (by rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl,
          Counts.add, Nat.mul_add_one])) (by omega)
      exact ⟨go, v, path.trans path', pc', tls', fun j n0 n13 => (regs' j n0 n13).trans
        (regs j n0 n13), same'⟩
    · simp only [short, false_and, ↓reduceIte] at rest ⊢
      exact ⟨go, t, path, rest.1, tls, fun j n0 _ => rest.2 j n0, same⟩

end BtcLean.Impl.ISA.X86.Witness
