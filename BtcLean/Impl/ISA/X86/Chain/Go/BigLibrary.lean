import BtcLean.Impl.ISA.Symbolic.Reversed
import BtcLean.Impl.ISA.X86.Chain.Go.Call
import BtcLean.Impl.ISA.X86.Chain.Go.NewBig

/-!
  # The arithmetic library of Go for the block validation of btcd on x86-64

  The proof-of-work code uses the package `math/big`. Each field is the
  theorem that a proof of the machine code of the function would give. The
  addresses are those of the linked binary. A field covers the calls that the
  block validation makes and nothing more.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh Limbs)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The functions of `math/big`. -/
structure BigLibrary (G : Program) : Prop where
  /-- `nat.setBytes` on an empty slice reads a big-endian number. -/
  setBytes : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n : Nat),
    Ready G S r m [(r 4 + 8#64, 48)] [(r 7, n)] G.deep G.fee → r 0 = 0#64 → r 3 = 0#64 →
    r 1 = 0#64 → r 6 = BitVec.ofNat 64 n → n ≤ 4096 → Shown (reads G.p) 1 (r 7, n) →
    Leads G.p G.lib ⟨0x557140#64, r, f, m, fs⟩
      (Returned G ⟨0x557140#64, r, f, m, fs⟩ [(r 4 + 8#64, 48)] G.fee fun q heap => ∃ len cap,
        cap ≤ n / 8 + 5 ∧ q 3 = BitVec.ofNat 64 len ∧ q 1 = BitVec.ofNat 64 cap ∧
          Fresh G.base m heap [] (q 0, 8 * cap) ∧
          Owned (reads G.p) (writes G.p) 8 (q 0, 8 * cap) ∧
          Limbs heap (q 0) len cap (reversed m (r 7) n))

end BtcLean.Impl.ISA.X86.Go
