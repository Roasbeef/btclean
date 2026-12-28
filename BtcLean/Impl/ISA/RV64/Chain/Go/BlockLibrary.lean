import BtcLean.Impl.ISA.RV64.Chain.Go.Call

/-!
  # Small runtime functions that the block checks of btcd use

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The comparison of memory and the random numbers of the runtime. -/
structure BlockLibrary (G : Program) : Prop where
  /-- `memequal` compares X12 bytes at X10 and at X11. -/
  memequal : ∀ (S : Given) (r : Nat → Word) (m : Memory) (n : Nat),
    Ready G S r m [] [(r 10, n), (r 11, n)] G.deep 0 → r 12 = BitVec.ofNat 64 n → n < 2 ^ 32 →
    Shown G.p.readable 1 (r 10, n) → Shown G.p.readable 1 (r 11, n) →
    Leads G.p G.lib ⟨0x12570#64, r, m⟩
      (Returned G ⟨0x12570#64, r, m⟩ [] 0 fun q _ =>
        q 10 = if ∀ i < n, m (r 10 + BitVec.ofNat 64 i) = m (r 11 + BitVec.ofNat 64 i) then 1#64
          else 0#64)
  /-- `rand` returns any number. -/
  rand : ∀ (S : Given) (r : Nat → Word) (m : Memory), Ready G S r m [] [] G.deep G.fee →
    Leads G.p G.lib ⟨0x7ccc0#64, r, m⟩
      (Returned G ⟨0x7ccc0#64, r, m⟩ [] G.fee fun _ _ => True)

end BtcLean.Impl.ISA.RV64.Go
