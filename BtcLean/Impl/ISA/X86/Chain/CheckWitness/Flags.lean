import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Rule
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Frame
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The search for witness data in CheckWitnessMalleation of Core on x86-64

  If the block has no commitment, no transaction may have witness data. A loop looks at the flag
  of each transaction.

  Checked claims:
  * `searched`: the loop goes to the rejection exactly if some transaction has witness data.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Rows TxRefAt keeps_after more_rows next_room next_rows)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {heap : Memory} {u : Nat → Word} {a fs : Word}
  {tx : Tx} {xs : List Tx} {g : Flags}

/-- The registers that the search leaves alone. -/
abbrev searchKept : List Nat := [3, 4, 5, 48]

/-- The search is over. -/
def Searched (P : Prop) (fs : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ t.fsBase = fs ∧ Keeps searchKept t.regs u ∧
    (t.pc = coreAMD64CheckWitnessMalleationBase + 240#64 ∧ P ∨
      t.pc = coreAMD64CheckWitnessMalleationBase + 274#64 ∧ ¬P)

set_option maxRecDepth 65536 in
/-- The search looks at the flags of all transactions. -/
theorem searched (code : Linked p CoreBlockAMD64.image heap)
    (rows : Rows (user p) (TxRefAt (user p)) 16 a (tx :: xs) heap)
    (room : a.toNat + 16 * (tx :: xs).length < 2 ^ 63) (u0 : u 0 = a)
    (u6 : u 6 = a + BitVec.ofNat 64 (16 * (tx :: xs).length)) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 265#64, u, g, heap, fs⟩
      (Searched (∀ y ∈ tx :: xs, y.isSegWit = false) fs u heap) := by
  have code' := code .checkWitnessMalleation
  induction xs generalizing tx a u g with
  | nil =>
    obtain ⟨⟨⟨shown, fixed⟩, d, ptr, object⟩, _⟩ := rows
    change Shown (reads p) 8 _ at shown
    change Fixed (writes p) _ at fixed
    obtain ⟨⟨shown', fixed'⟩, _, _, _, _, _, segwit, _, _⟩ := object
    change Shown (reads p) 8 _ at shown'
    change Fixed (writes p) _ at fixed'
    x_run code' 240 265 274
    cases flag : tx.isSegWit
    all_goals simp only [flag, Bool.false_eq_true, ite_false, ite_true] at segwit ⊢
    · refine leads_branch (fun _ => ?_) fun no => absurd (by decide) no
      x_run code' 240 265 274
      refine leads_branch (fun _ => ?_) fun no => absurd rfl no
      exact .done ⟨rfl, rfl, by x_keeps, .inl ⟨rfl, by simpa using flag⟩⟩
    · refine .done ⟨rfl, rfl, by x_keeps, .inr ⟨rfl, by simp [flag]⟩⟩
  | cons y ys ih =>
    obtain ⟨⟨⟨shown, fixed⟩, d, ptr, object⟩, rows⟩ := rows
    change Shown (reads p) 8 _ at shown
    change Fixed (writes p) _ at fixed
    obtain ⟨⟨shown', fixed'⟩, _, _, _, _, _, segwit, _, _⟩ := object
    change Shown (reads p) 8 _ at shown'
    change Fixed (writes p) _ at fixed'
    x_run code' 240 265 274
    cases flag : tx.isSegWit
    all_goals simp only [flag, Bool.false_eq_true, ite_false, ite_true] at segwit ⊢
    · refine leads_branch (fun _ => ?_) fun no => absurd (by decide) no
      x_run code' 240 265 274
      refine leads_branch (fun yes => ?_) fun _ => ?_
      · exact absurd yes (more_rows (by decide) room)
      refine (ih rows (next_room room) ?_ ?_).mono ?_
      · x_fact
      · x_fact
        exact next_rows
      · rintro t ⟨same, tls, keeps, h⟩
        refine ⟨same, tls, keeps_after keeps (by x_keeps), ?_⟩
        rwa [List.forall_mem_cons, and_iff_right flag]
    · refine .done ⟨rfl, rfl, by x_keeps, .inr ⟨rfl, by simp [flag]⟩⟩

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
