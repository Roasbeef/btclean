import BtcLean.Impl.ISA.RV64.Chain.Go.Big
import BtcLean.Impl.ISA.RV64.Chain.Go.OrderWord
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
    Leads G.p G.lib ⟨0x11b458#64, r, m⟩
      (Returned G ⟨0x11b458#64, r, m⟩ [(r 2 + 8#64, 48)] G.fee fun q heap => ∃ len cap,
        cap ≤ n / 8 + 5 ∧ q 11 = BitVec.ofNat 64 len ∧ q 12 = BitVec.ofNat 64 cap ∧
          Fresh G m heap [] (q 10, 8 * cap) ∧
          Owned G.p.readable G.p.writable 8 (q 10, 8 * cap) ∧
          Limbs heap (q 10) len cap (reversed m (r 13) n))
  /-- `nat.lsh` shifts a number to the left by X16 bits. The slice for the result
  is also the operand, and the result may keep its storage. -/
  lsh : ∀ (S : Given) (r : Nat → Word) (m : Memory) (len cap v : Nat),
    Ready G S r m [(r 2 + 8#64, 56), (r 10, 8 * cap)] [] G.deep G.fee →
    r 11 = BitVec.ofNat 64 len → r 12 = BitVec.ofNat 64 cap → r 13 = r 10 → r 14 = r 11 →
    r 15 = r 12 → cap ≤ 64 → (r 16).toNat ≤ 4096 →
    Owned G.p.readable G.p.writable 8 (r 10, 8 * cap) → Limbs m (r 10) len cap v →
    Leads G.p G.lib ⟨0x119210#64, r, m⟩
      (Returned G ⟨0x119210#64, r, m⟩ [(r 2 + 8#64, 56), (r 10, 8 * cap)] G.fee fun q heap =>
        ∃ len' cap', cap' ≤ max cap (len + (r 16).toNat / 64 + 5) ∧
          q 11 = BitVec.ofNat 64 len' ∧ q 12 = BitVec.ofNat 64 cap' ∧
          Fresh G m heap [(r 10, 8 * cap)] (q 10, 8 * cap') ∧
          Owned G.p.readable G.p.writable 8 (q 10, 8 * cap') ∧
          Limbs heap (q 10) len' cap' (v * 2 ^ (r 16).toNat))
  /-- `(*Int).Cmp` compares two integers. -/
  cmp : ∀ (S : Given) (r : Nat → Word) (m : Memory) (d d' : Word) (len cap len' cap' : Nat)
    (x y : Int), Ready G S r m [(r 2 + 8#64, 16)]
      [(r 10, 32), (d, 8 * cap), (r 11, 32), (d', 8 * cap')] G.deep 0 →
    Shown G.p.readable 8 (r 10, 32) → Shown G.p.readable 8 (d, 8 * cap) →
    Shown G.p.readable 8 (r 11, 32) → Shown G.p.readable 8 (d', 8 * cap') →
    Big m (r 10) d len cap x → Big m (r 11) d' len' cap' y →
    Leads G.p G.lib ⟨0x116290#64, r, m⟩
      (Returned G ⟨0x116290#64, r, m⟩ [(r 2 + 8#64, 16)] 0 fun q _ => q 10 = orderWord x y)

end BtcLean.Impl.ISA.RV64.Go
