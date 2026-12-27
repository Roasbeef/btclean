import BtcLean.Impl.ISA.RV64.Chain.Go.Big
import BtcLean.Impl.ISA.Symbolic.Reversed

/-!
  # The arithmetic library of Go for the block validation of btcd on RV64

  The proof-of-work code uses the package `math/big`. Each field is the
  theorem that a proof of the machine code of the function would give. The
  addresses are those of the linked binary. A field covers the calls that the
  block validation makes and nothing more.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The functions of `math/big`. -/
structure BigLibrary (G : Program) : Prop where
  /-- `nat.setBytes` on an empty slice reads a big-endian number. -/
  setBytes : ∀ (S : Given) (r : Nat → Word) (m : Memory) (n : Nat),
    Ready G S r m [(r 2 + 8#64, 48)] [(r 13, n)] G.deep G.fee → r 10 = 0#64 → r 11 = 0#64 →
    r 12 = 0#64 → r 14 = BitVec.ofNat 64 n → n ≤ 4096 → Shown G.p.readable 1 (r 13, n) →
    Leads G.p G.lib ⟨0x11bf30#64, r, m⟩
      (Returned G ⟨0x11bf30#64, r, m⟩ [(r 2 + 8#64, 48)] G.fee fun q heap => ∃ len cap,
        q 11 = BitVec.ofNat 64 len ∧ q 12 = BitVec.ofNat 64 cap ∧
          Fresh G m heap [] (q 10, 8 * cap) ∧
          Owned G.p.readable G.p.writable 8 (q 10, 8 * cap) ∧
          Limbs heap (q 10) len cap (reversed m (r 13) n))

end BtcLean.Impl.ISA.RV64.Go
