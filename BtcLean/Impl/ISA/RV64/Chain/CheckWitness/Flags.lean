import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Frame

/-!
  # The search for witness data in CheckWitnessMalleation of Core on RV64

  If the block has no commitment, no transaction may have witness data. A loop looks at the flag
  of each transaction.

  Checked claims:
  * `searched`: the loop goes to the rejection exactly if some transaction has witness data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {heap : Memory} {u : Nat → Word} {a : Word}
  {tx : Tx} {xs : List Tx}

/-- The registers that the loops leave alone. -/
abbrev searchKept : List Nat := [2, 3, 4, 8, 9, 18, 23, 24, 25, 26, 27]

/-- The search is over. -/
def Searched (P : Prop) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ Keeps searchKept t.regs u ∧
    (t.pc = coreRV64CheckWitnessMalleationBase + 206#64 ∧ P ∨
      t.pc = coreRV64CheckWitnessMalleationBase + 224#64 ∧ ¬P)

set_option maxRecDepth 65536 in
/-- The search looks at the flags of all transactions. -/
theorem searched (code : Linked p CoreBlockRV64.image heap)
    (rows : Rows p (TxRefAt p) 16 a (tx :: xs) heap)
    (room : a.toNat + 16 * (tx :: xs).length < 2 ^ 63) (u15 : u 15 = a)
    (u11 : u 11 = a + BitVec.ofNat 64 (16 * (tx :: xs).length)) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 216#64, u, heap⟩
      (Searched (∀ y ∈ tx :: xs, y.isSegWit = false) u heap) := by
  have code' := code .checkWitnessMalleation
  induction xs generalizing tx a u with
  | nil =>
    obtain ⟨⟨⟨shown, fixed⟩, d, ptr, object⟩, _⟩ := rows
    obtain ⟨⟨shown', fixed'⟩, _, _, _, _, _, segwit, _, _⟩ := object
    rv_run code' 206 216 224
    cases flag : tx.isSegWit
    all_goals simp only [flag, Bool.false_eq_true, ite_false, ite_true] at segwit ⊢
    · rv_run code' 206 216 224
      refine leads_branch (fun _ => ?_) fun no => absurd rfl no
      refine .done ⟨rfl, by rv_keeps, .inl ⟨rfl, by simpa using flag⟩⟩
    · refine .done ⟨rfl, by rv_keeps, .inr ⟨rfl, by simp [flag]⟩⟩
  | cons y ys ih =>
    obtain ⟨⟨⟨shown, fixed⟩, d, ptr, object⟩, rows⟩ := rows
    obtain ⟨⟨shown', fixed'⟩, _, _, _, _, _, segwit, _, _⟩ := object
    rv_run code' 206 216 224
    cases flag : tx.isSegWit
    all_goals simp only [flag, Bool.false_eq_true, ite_false, ite_true] at segwit ⊢
    · rv_run code' 206 216 224
      refine leads_branch (fun yes => absurd yes (more_rows (by decide) room)) fun _ => ?_
      refine (ih rows (next_room room) ?_ ?_).mono ?_
      · rv_fact
      · rv_fact
        exact next_rows
      · rintro t ⟨same, keeps, h⟩
        refine ⟨same, keeps_after keeps (by rv_keeps), ?_⟩
        rwa [List.forall_mem_cons, and_iff_right flag]
    · refine .done ⟨rfl, by rv_keeps, .inr ⟨rfl, by simp [flag]⟩⟩

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
