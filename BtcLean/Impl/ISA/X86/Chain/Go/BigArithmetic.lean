import BtcLean.Impl.ISA.RV64.Chain.Go.Big
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # The arithmetic of big integers for the block validation of btcd on x86-64

  The difficulty code uses the package `math/big`. Each field is the theorem
  that a proof of the machine code of the function would give. The addresses
  are those of the linked binary. A field covers the calls that the block
  validation makes and nothing more. So a result goes to an integer that is
  still zero, or to the operand.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Big Fresh)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function has set the integer at `a` to `z`. Its slice has at most `most`
words. It is new, or it lies in the ranges `old`. -/
def SetBig (G : Program) (m heap : Memory) (old : List (Word × Nat)) (a : Word) (most : Nat)
    (z : Int) : Prop :=
  ∃ d len cap, cap ≤ most ∧ Fresh G.base m heap old (d, 8 * cap) ∧
    Owned (reads G.p) (writes G.p) 8 (d, 8 * cap) ∧ Big heap a d len cap z

/-- The functions of `math/big` for the difficulty. -/
structure BigArithmetic (G : Program) : Prop where
  /-- `(*Int).Bytes` returns the bytes of an integer. The difficulty code uses
  only their number. -/
  bytes : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (d : Word)
    (len cap : Nat) (x : Int),
    Ready G S r m [(r 4 + 8#64, 8)] [(r 0, 32), (d, 8 * cap)] G.deep G.fee →
    Shown (reads G.p) 8 (r 0, 32) → Shown (reads G.p) 8 (d, 8 * cap) →
    Big m (r 0) d len cap x → cap ≤ 4096 →
    Leads G.p G.lib ⟨0x54ecc0#64, r, f, m, fs⟩
      (Returned G ⟨0x54ecc0#64, r, f, m, fs⟩ [(r 4 + 8#64, 8)] G.fee fun q _ =>
        q 3 = BitVec.ofNat 64 ((Nat.size x.natAbs + 7) / 8))
  /-- `(*Int).Rsh` shifts an integer to the right by RCX bits. The integer is
  also the operand. -/
  rsh : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (d : Word)
    (len cap : Nat) (x : Int),
    Ready G S r m [(r 4 + 8#64, 24), (r 0, 32), (d, 8 * cap)] [] G.deep G.fee →
    r 3 = r 0 → Owned (reads G.p) (writes G.p) 8 (r 0, 32) →
    Owned (reads G.p) (writes G.p) 8 (d, 8 * cap) → Big m (r 0) d len cap x → 0 ≤ x →
    cap ≤ 4096 →
    Leads G.p G.lib ⟨0x550b40#64, r, f, m, fs⟩
      (Returned G ⟨0x550b40#64, r, f, m, fs⟩ [(r 4 + 8#64, 24), (r 0, 32), (d, 8 * cap)] G.fee
        fun q heap => q 0 = r 0 ∧
          SetBig G m heap [(d, 8 * cap)] (r 0) cap (x / 2 ^ (r 1).toNat))
  /-- `(*Int).Add` sets an integer that is zero to a sum. -/
  add : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (d d' : Word)
    (len cap len' cap' : Nat)
    (x y : Int), Ready G S r m [(r 4 + 8#64, 24), (r 0, 32)]
      [(r 3, 32), (d, 8 * cap), (r 1, 32), (d', 8 * cap')] G.deep G.fee →
    Owned (reads G.p) (writes G.p) 8 (r 0, 32) → Big m (r 0) 0 0 0 0 →
    Shown (reads G.p) 8 (r 3, 32) → Shown (reads G.p) 8 (d, 8 * cap) →
    Big m (r 3) d len cap x → 0 ≤ x → cap ≤ 4096 →
    Shown (reads G.p) 8 (r 1, 32) → Shown (reads G.p) 8 (d', 8 * cap') →
    Big m (r 1) d' len' cap' y → 0 ≤ y → cap' ≤ 4096 →
    Leads G.p G.lib ⟨0x54dde0#64, r, f, m, fs⟩
      (Returned G ⟨0x54dde0#64, r, f, m, fs⟩ [(r 4 + 8#64, 24), (r 0, 32)] G.fee fun q heap =>
        q 0 = r 0 ∧ SetBig G m heap [] (r 0) (max len len' + 5) (x + y))
  /-- `(*Int).Add` adds a number to an integer and stores the sum in the same
  integer. -/
  addSelf : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (d d' : Word)
    (len cap len' cap' : Nat) (x y : Int),
    Ready G S r m [(r 4 + 8#64, 24), (r 0, 32), (d', 8 * cap')] [(r 3, 32), (d, 8 * cap)]
      G.deep G.fee →
    r 1 = r 0 → Owned (reads G.p) (writes G.p) 8 (r 0, 32) →
    Owned (reads G.p) (writes G.p) 8 (d', 8 * cap') → Big m (r 0) d' len' cap' y → 0 ≤ y →
    cap' ≤ 4096 → Shown (reads G.p) 8 (r 3, 32) → Shown (reads G.p) 8 (d, 8 * cap) →
    Big m (r 3) d len cap x → 0 ≤ x → cap ≤ 4096 →
    Leads G.p G.lib ⟨0x54dde0#64, r, f, m, fs⟩
      (Returned G ⟨0x54dde0#64, r, f, m, fs⟩ [(r 4 + 8#64, 24), (r 0, 32), (d', 8 * cap')] G.fee
        fun q heap => q 0 = r 0 ∧
          SetBig G m heap [(d', 8 * cap')] (r 0) (max cap' (max len len' + 5)) (x + y))
  /-- `(*Int).Div` sets an integer that is zero to a quotient. -/
  div : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (d d' : Word)
    (len cap len' cap' : Nat)
    (x y : Int), Ready G S r m [(r 4 + 8#64, 24), (r 0, 32)]
      [(r 3, 32), (d, 8 * cap), (r 1, 32), (d', 8 * cap')] G.deep G.fee →
    Owned (reads G.p) (writes G.p) 8 (r 0, 32) → Big m (r 0) 0 0 0 0 →
    Shown (reads G.p) 8 (r 3, 32) → Shown (reads G.p) 8 (d, 8 * cap) →
    Big m (r 3) d len cap x → 0 ≤ x → cap ≤ 4096 →
    Shown (reads G.p) 8 (r 1, 32) → Shown (reads G.p) 8 (d', 8 * cap') →
    Big m (r 1) d' len' cap' y → 0 < y → cap' ≤ 4096 →
    Leads G.p G.lib ⟨0x54e460#64, r, f, m, fs⟩
      (Returned G ⟨0x54e460#64, r, f, m, fs⟩ [(r 4 + 8#64, 24), (r 0, 32)] G.fee fun q heap =>
        q 0 = r 0 ∧ SetBig G m heap [] (r 0) (len + 5) (x / y))
  /-- `(*Int).Div` divides an integer and stores the result in the same
  integer. -/
  divSelf : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (d d' : Word)
    (len cap len' cap' : Nat) (x y : Int),
    Ready G S r m [(r 4 + 8#64, 24), (r 0, 32), (d, 8 * cap)] [(r 1, 32), (d', 8 * cap')]
      G.deep G.fee →
    r 3 = r 0 → Owned (reads G.p) (writes G.p) 8 (r 0, 32) →
    Owned (reads G.p) (writes G.p) 8 (d, 8 * cap) → Big m (r 0) d len cap x → 0 ≤ x →
    cap ≤ 4096 → Shown (reads G.p) 8 (r 1, 32) → Shown (reads G.p) 8 (d', 8 * cap') →
    Big m (r 1) d' len' cap' y → 0 < y → cap' ≤ 4096 →
    Leads G.p G.lib ⟨0x54e460#64, r, f, m, fs⟩
      (Returned G ⟨0x54e460#64, r, f, m, fs⟩ [(r 4 + 8#64, 24), (r 0, 32), (d, 8 * cap)] G.fee
        fun q heap => q 0 = r 0 ∧
          SetBig G m heap [(d, 8 * cap)] (r 0) (max cap (len + 5)) (x / y))
  /-- `(*Int).mul` sets an integer that is zero to a product. RBX is zero, so
  the function takes its own scratch space. -/
  mul : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (d d' : Word)
    (len cap len' cap' : Nat)
    (x y : Int), Ready G S r m [(r 4 + 8#64, 32), (r 0, 32)]
      [(r 1, 32), (d, 8 * cap), (r 7, 32), (d', 8 * cap')] G.deep G.fee →
    r 3 = 0#64 → Owned (reads G.p) (writes G.p) 8 (r 0, 32) → Big m (r 0) 0 0 0 0 →
    Shown (reads G.p) 8 (r 1, 32) → Shown (reads G.p) 8 (d, 8 * cap) →
    Big m (r 1) d len cap x → cap ≤ 2048 →
    Shown (reads G.p) 8 (r 7, 32) → Shown (reads G.p) 8 (d', 8 * cap') →
    Big m (r 7) d' len' cap' y → cap' ≤ 2048 →
    Leads G.p G.lib ⟨0x54e1a0#64, r, f, m, fs⟩
      (Returned G ⟨0x54e1a0#64, r, f, m, fs⟩ [(r 4 + 8#64, 32), (r 0, 32)] G.fee fun _ heap =>
        SetBig G m heap [] (r 0) (len + len' + 5) (x * y))

end BtcLean.Impl.ISA.X86.Go
