import BtcLean.Impl.ISA.RV64.Chain.Go.Call
import BtcLean.Impl.ISA.RV64.Chain.Go.Signed

/-!
  # The sort functions for block times

  btcd turns a slice of times into an interface value and passes it to
  `sort.Sort`. Each field is the theorem that a proof of the machine code would
  give.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of the methods of `timeSorter` for `sort.Interface`. -/
abbrev sorterTable : Word := 0x5ebfb0#64

/-- The functions that sort. -/
structure SortLibrary (G : Program) : Prop where
  /-- `convTslice` stores a slice that is not nil in a new object. -/
  convSlice : ∀ (S : Given) (r : Nat → Word) (m : Memory),
    Ready G S r m [(r 2 + 8#64, 24)] [] G.deep G.fee → r 10 ≠ 0#64 →
    Leads G.p G.lib ⟨0x7a468#64, r, m⟩
      (Returned G ⟨0x7a468#64, r, m⟩ [(r 2 + 8#64, 24)] G.fee fun q heap =>
        Fresh G m heap [] (q 10, 24) ∧ Owned G.p.readable G.p.writable 8 (q 10, 24) ∧
          readLE heap (q 10) 8 = r 10 ∧ readLE heap (q 10 + 8#64) 8 = r 11 ∧
          readLE heap (q 10 + 16#64) 8 = r 12)
  /-- `sort.Sort` sorts the slice that X11 points to. -/
  sortTimes : ∀ (S : Given) (r : Nat → Word) (m : Memory) (d : Word) (n : Nat),
    Ready G S r m [(r 2 + 8#64, 16), (d, 8 * n)] [(r 11, 24)] G.deep G.fee →
    r 10 = sorterTable → Shown G.p.readable 8 (r 11, 24) → readLE m (r 11) 8 = d →
    readLE m (r 11 + 8#64) 8 = BitVec.ofNat 64 n → n ≤ 4096 →
    Owned G.p.readable G.p.writable 8 (d, 8 * n) →
    Leads G.p G.lib ⟨0x174e08#64, r, m⟩
      (Returned G ⟨0x174e08#64, r, m⟩ [(r 2 + 8#64, 16), (d, 8 * n)] G.fee fun _ heap =>
        (signedWords heap d n).Perm (signedWords m d n) ∧
          (signedWords heap d n).Pairwise (· ≤ ·))

end BtcLean.Impl.ISA.RV64.Go
