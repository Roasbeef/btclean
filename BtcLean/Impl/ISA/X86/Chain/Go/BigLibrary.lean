import BtcLean.Impl.ISA.RV64.Chain.Go.OrderWord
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
open BtcLean.Impl.ISA.RV64.Go (Given Fresh Limbs Big orderWord)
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
  /-- `nat.lsh` shifts a number to the left by R9 bits. The slice for the result
  is also the operand, and the result may keep its storage. -/
  lsh : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (len cap v : Nat),
    Ready G S r m [(r 4 + 8#64, 56), (r 0, 8 * cap)] [] G.deep G.fee →
    r 3 = BitVec.ofNat 64 len → r 1 = BitVec.ofNat 64 cap → r 7 = r 0 → r 6 = r 3 →
    r 8 = r 1 → cap ≤ 64 → (r 9).toNat ≤ 4096 →
    Owned (reads G.p) (writes G.p) 8 (r 0, 8 * cap) → Limbs m (r 0) len cap v →
    Leads G.p G.lib ⟨0x5532c0#64, r, f, m, fs⟩
      (Returned G ⟨0x5532c0#64, r, f, m, fs⟩ [(r 4 + 8#64, 56), (r 0, 8 * cap)] G.fee fun q heap =>
        ∃ len' cap', cap' ≤ max cap (len + (r 9).toNat / 64 + 5) ∧
          q 3 = BitVec.ofNat 64 len' ∧ q 1 = BitVec.ofNat 64 cap' ∧
          Fresh G.base m heap [(r 0, 8 * cap)] (q 0, 8 * cap') ∧
          Owned (reads G.p) (writes G.p) 8 (q 0, 8 * cap') ∧
          Limbs heap (q 0) len' cap' (v * 2 ^ (r 9).toNat))
  /-- `(*Int).Cmp` compares two integers. -/
  cmp : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (d d' : Word)
    (len cap len' cap' : Nat)
    (x y : Int), Ready G S r m [(r 4 + 8#64, 16)]
      [(r 0, 32), (d, 8 * cap), (r 3, 32), (d', 8 * cap')] G.deep 0 →
    Shown (reads G.p) 8 (r 0, 32) → Shown (reads G.p) 8 (d, 8 * cap) →
    Shown (reads G.p) 8 (r 3, 32) → Shown (reads G.p) 8 (d', 8 * cap') →
    Big m (r 0) d len cap x → Big m (r 3) d' len' cap' y →
    Leads G.p G.lib ⟨0x54ea80#64, r, f, m, fs⟩
      (Returned G ⟨0x54ea80#64, r, f, m, fs⟩ [(r 4 + 8#64, 16)] 0 fun q _ => q 0 = orderWord x y)

end BtcLean.Impl.ISA.X86.Go
