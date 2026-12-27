import BtcLean.Impl.ISA.X86.Chain.WitnessSigOps.Count

/-!
# Core's signature operations of a witness program on x86-64

`WitnessSigOps` gives the signature operations that Core counts for a witness
program and the witness of its input.

Checked claims:

* `leads_witnessSigOps`: the machine code returns the low half of the count of
  the Lean rule `witnessSigOps`. It returns every block that it gets.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r : Nat → Word}
  {f : Flags} {b : Word} {program : List UInt8} {witness : List (List UInt8)} {v c : Nat}
  {m : Memory}

/-- `WitnessSigOps` returns the count for a witness program. -/
theorem leads_witnessSigOps (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (callees : Linked p CoreBlockAMD64.image m) (cover : lib.Covers (heapLibrary (native H)))
    (site : ItemSite p H r v program b c witness m) :
    Leads p lib ⟨coreAMD64WitnessSigOpsBase, r, f, m, fs⟩ (ItemBack H r f fs
      (witnessSigOps v program witness) (witness.getLast?.getD []).length m) := by
  refine (itemStart host code callees site).bind ?_
  rintro t (⟨back, keeps, since, value⟩ | ⟨item, last, count, now⟩)
  · exact .done ⟨back, keeps, since.less (Nat.zero_le _), value⟩
  have few : item.length < 2 ^ 30 := by
    have := site.small
    rw [last] at this
    exact Nat.lt_of_le_of_lt this (by decide)
  refine from_there (itemPlace host cover site last now) ?_
  rintro u g heap ⟨s, d, placed, u0, u3, u12, u2⟩
  refine from_there (itemCopy host site few placed u0 u3 u12 u2) ?_
  rintro u g heap ⟨placed, script⟩
  rw [count, last, Option.getD_some]
  exact itemCount host cover site few placed script

end BtcLean.Impl.ISA.X86.Chain
