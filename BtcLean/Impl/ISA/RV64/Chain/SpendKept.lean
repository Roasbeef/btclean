import BtcLean.Impl.ISA.RV64.Chain.BtcdSpentCopy

/-!
  # The stack frame of btcd's connectTransaction on RV64

  Checked claims:
  * `SpendKept.same`: the slots stay while their memory does.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What the function keeps on its stack during the loop over the inputs. -/
structure SpendKept (u : Nat → Word) (height len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551432#64) 8 = u 1
  /-- The number of inputs. -/
  count : readLE m (u 2 + 18446744073709551520#64) 8 = BitVec.ofNat 64 len
  /-- The view. -/
  view : readLE m (u 2 + 8#64) 8 = u 10
  /-- The transaction. -/
  tx : readLE m (u 2 + 16#64) 8 = u 11
  /-- The height. -/
  at_ : readLE m (u 2 + 24#64) 4 = BitVec.ofNat 64 height
  /-- The pointer to the slice of spent coins. -/
  list : readLE m (u 2 + 32#64) 8 = u 13
  /-- The map of the view. -/
  map : readLE m (u 10) 8 = p

variable {u : Nat → Word} {m heap : Memory} {height : Nat} {p h : Word} {len : Nat}

/-- The slots stay while their memory does. -/
theorem SpendKept.same {len : Nat} (h : SpendKept u height len p m)
    (same : ∀ s ∈ connectTxSlots (u 2) (u 10), Same s m heap) : SpendKept u height len p heap := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at same
  obtain ⟨one, two, -, three, four⟩ := same
  exact ⟨(one.read (by region)).trans h.back, (two.read (by region)).trans h.count,
    (three.read (by region)).trans h.view, (three.read (by region)).trans h.tx,
    (three.read (by region)).trans h.at_, (three.read (by region)).trans h.list,
    (four.read (by region)).trans h.map⟩

end BtcLean.Impl.ISA.RV64.Chain
