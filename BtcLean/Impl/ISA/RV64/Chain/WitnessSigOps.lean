import BtcLean.Impl.ISA.RV64.Chain.WitnessSigOps.Count

/-!
# Core's signature operations of a witness program on RV64

`WitnessSigOps` gives the signature operations that Core counts for a witness
program and the witness of its input.

Checked claims:

* `leads_witnessSigOps`: the machine code returns the low half of the count of
  the Lean rule `witnessSigOps`. It returns every block that it gets.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell b d : Word} {program item : List UInt8} {witness : List (List UInt8)} {v c n cost : Nat}
  {m mid heap : Memory}

/-- `WitnessSigOps` returns the count for a witness program. -/
theorem leads_witnessSigOps (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (callees : Linked p CoreBlockRV64.image m) (cover : lib.Covers (heapLibrary H))
    (site : ItemSite p H r v program b c witness m) :
    Leads p lib ⟨coreRV64WitnessSigOpsBase, r, m⟩ (ItemBack H r
      (witnessSigOps v program witness) (witness.getLast?.getD []).length m) := by
  refine (itemStart host code callees site).bind ?_
  rintro t (⟨back, keeps, since, value⟩ | ⟨item, last, count, now⟩)
  · exact .done ⟨back, keeps, since.less (Nat.zero_le _), value⟩
  have few : item.length < 2 ^ 30 := by
    have := site.small
    rw [last] at this
    exact Nat.lt_of_le_of_lt this (by decide)
  refine (itemPlace cover site last now).bind ?_
  rintro ⟨pc, u, heap⟩ ⟨at_, s, d, placed, u15, u9, u18, u20, u19⟩
  dsimp only at at_ placed u15 u9 u18 u20 u19
  subst at_
  refine (itemCopy site few placed u15 u9 u18 u20 u19).bind ?_
  rintro ⟨pc, u, heap⟩ ⟨at_, placed, script⟩
  dsimp only at at_ placed script
  subst at_
  rw [count, last, Option.getD_some]
  exact itemCount cover site few placed script

end BtcLean.Impl.ISA.RV64.Chain
