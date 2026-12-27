import BtcLean.Impl.ISA.RV64.Chain.Go.Signed
import BtcLean.Impl.ISA.X86.Chain.Go.Call

/-!
  # The sort functions for block times

  btcd turns a slice of times into an interface value and passes it to
  `sort.Sort`. Each field is the theorem that a proof of the machine code would
  give.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (signedWords Given Fresh)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of the methods of `timeSorter` for `sort.Interface`. -/
abbrev sorterTable : Word := 0xb00ca0#64

/-- The functions that sort. -/
structure SortLibrary (G : Program) : Prop where
  /-- `convTslice` stores a slice that is not nil in a new object. -/
  convSlice : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word),
    Ready G S r m [(r 4 + 8#64, 24)] [] G.deep G.fee → r 0 ≠ 0#64 →
    Leads G.p G.lib ⟨0x485f40#64, r, f, m, fs⟩
      (Returned G ⟨0x485f40#64, r, f, m, fs⟩ [(r 4 + 8#64, 24)] G.fee fun q heap =>
        Fresh G.base m heap [] (q 0, 24) ∧ Owned (reads G.p) (writes G.p) 8 (q 0, 24) ∧
          readLE heap (q 0) 8 = r 0 ∧ readLE heap (q 0 + 8#64) 8 = r 3 ∧
          readLE heap (q 0 + 16#64) 8 = r 1)
  /-- `sort.Sort` sorts the slice that RBX points to. -/
  sortTimes : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (d : Word)
    (n : Nat),
    Ready G S r m [(r 4 + 8#64, 16), (d, 8 * n)] [(r 3, 24)] G.deep G.fee →
    r 0 = sorterTable → Shown (reads G.p) 8 (r 3, 24) → readLE m (r 3) 8 = d →
    readLE m (r 3 + 8#64) 8 = BitVec.ofNat 64 n → n ≤ 4096 →
    Owned (reads G.p) (writes G.p) 8 (d, 8 * n) →
    Leads G.p G.lib ⟨0x5d9ce0#64, r, f, m, fs⟩
      (Returned G ⟨0x5d9ce0#64, r, f, m, fs⟩ [(r 4 + 8#64, 16), (d, 8 * n)] G.fee fun _ heap =>
        (signedWords heap d n).Perm (signedWords m d n) ∧
          (signedWords heap d n).Pairwise (· ≤ ·))

end BtcLean.Impl.ISA.X86.Go
