import BtcLean.Impl.ISA.Spend.TxInstalled

/-!
  # Installing additional linked text beside the original btcd caller

  Both layouts use the same script addresses, count and selected slot.
  Additional helpers may be interleaved with the existing images in
  address order.

  Checked claims:
  * Every ordered subset of installed segments is installed.
  * Adding images between the scripts and the table retains all earlier
    segments of the split caller.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Memory)
open Tokenizer (word)
open RV64.EngineWitness (Segment)

/-- An ordered sublayout of an installed image retains every listed byte. -/
theorem RV64.EngineWitness.Segment.Installed.subset {m : Memory}
    {all parts : List Segment} (h : Segment.Installed m all)
    (ok : Segment.ordered 0 parts = true) (incl : parts ⊆ all) : Segment.Installed m parts := by
  refine ⟨ok, ?_⟩
  funext x
  unfold Segment.loadWith
  split
  · rename_i hit
    obtain ⟨seg, mem, inside⟩ := List.any_eq_true.mp hit
    have size := of_decide_eq_true inside
    have same := (Segment.installed ok mem _ size).trans (h.installed (incl mem) _ size).symm
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
      BitVec.sub_add_cancel] at same
    exact same
  · rfl

/-- Interleaving extra linked images retains the original constructor fields and scripts. -/
theorem Spend.SplitFixture.parts_subset {i n : Nat} {sig pk : List UInt8}
    {prior more : List Segment} (incl : prior ⊆ more) :
    SplitFixture.parts i n sig pk prior ⊆ SplitFixture.parts i n sig pk more := by
  intro seg mem
  simp only [Spend.SplitFixture.parts, List.mem_append] at mem ⊢
  exact mem.imp_right (Or.imp_left (fun prior => incl prior))

end BtcLean.Impl.ISA
