import BtcLean.Impl.ISA.X86.Chain.Go.Call

/-!
  # Small runtime functions that the block checks of btcd use on x86-64

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The comparison of memory and the random numbers of the runtime. -/
structure BlockLibrary (G : Program) : Prop where
  /-- `memequal` compares RCX bytes at RAX and at RBX. The result is in AL. The
  code leaves other bits of RAX as they are. -/
  memequal : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n : Nat),
    Ready G S r m [] [(r 0, n), (r 3, n)] G.deep 0 → r 1 = BitVec.ofNat 64 n → n < 2 ^ 32 →
    Shown (reads G.p) 1 (r 0, n) → Shown (reads G.p) 1 (r 3, n) →
    Leads G.p G.lib ⟨0x4037a0#64, r, f, m, fs⟩
      (Returned G ⟨0x4037a0#64, r, f, m, fs⟩ [] 0 fun q _ =>
        (q 0).setWidth 8 =
          if ∀ i < n, m (r 0 + BitVec.ofNat 64 i) = m (r 3 + BitVec.ofNat 64 i) then 1#8 else 0#8)
  /-- `rand` returns any number. -/
  rand : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word),
    Ready G S r m [] [] G.deep G.fee →
    Leads G.p G.lib ⟨0x489700#64, r, f, m, fs⟩
      (Returned G ⟨0x489700#64, r, f, m, fs⟩ [] G.fee fun _ _ => True)

end BtcLean.Impl.ISA.X86.Go
