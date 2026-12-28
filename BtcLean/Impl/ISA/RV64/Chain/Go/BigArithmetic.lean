import BtcLean.Impl.ISA.RV64.Chain.Go.Big
import BtcLean.Impl.ISA.RV64.Chain.Go.Returned

/-!
  # The arithmetic of big integers for the block validation of btcd on RV64

  The difficulty code uses the package `math/big`. Each field is the theorem
  that a proof of the machine code of the function would give. The addresses
  are those of the linked binary. A field covers the calls that the block
  validation makes and nothing more. So a result goes to an integer that is
  still zero, or to the operand.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function has set the integer at `a` to `z`. Its slice has at most `most`
words. It is new, or it lies in the ranges `old`. -/
def SetBig (G : Program) (m heap : Memory) (old : List (Word × Nat)) (a : Word) (most : Nat)
    (z : Int) : Prop :=
  ∃ d len cap, cap ≤ most ∧ Fresh G m heap old (d, 8 * cap) ∧
    Owned G.p.readable G.p.writable 8 (d, 8 * cap) ∧ Big heap a d len cap z

/-- The functions of `math/big` for the difficulty. -/
structure BigArithmetic (G : Program) : Prop where
  /-- `(*Int).Bytes` returns the bytes of an integer. The difficulty code uses
  only their number. -/
  bytes : ∀ (S : Given) (r : Nat → Word) (m : Memory) (d : Word) (len cap : Nat) (x : Int),
    Ready G S r m [(r 2 + 8#64, 8)] [(r 10, 32), (d, 8 * cap)] G.deep G.fee →
    Shown G.p.readable 8 (r 10, 32) → Shown G.p.readable 8 (d, 8 * cap) →
    Big m (r 10) d len cap x → cap ≤ 4096 →
    Leads G.p G.lib ⟨0x116458#64, r, m⟩
      (Returned G ⟨0x116458#64, r, m⟩ [(r 2 + 8#64, 8)] G.fee fun q _ =>
        q 11 = BitVec.ofNat 64 ((Nat.size x.natAbs + 7) / 8))
  /-- `(*Int).Rsh` shifts an integer to the right by X12 bits. The integer is
  also the operand. -/
  rsh : ∀ (S : Given) (r : Nat → Word) (m : Memory) (d : Word) (len cap : Nat) (x : Int),
    Ready G S r m [(r 2 + 8#64, 24), (r 10, 32), (d, 8 * cap)] [] G.deep G.fee →
    r 11 = r 10 → Owned G.p.readable G.p.writable 8 (r 10, 32) →
    Owned G.p.readable G.p.writable 8 (d, 8 * cap) → Big m (r 10) d len cap x → 0 ≤ x →
    cap ≤ 4096 →
    Leads G.p G.lib ⟨0x117768#64, r, m⟩
      (Returned G ⟨0x117768#64, r, m⟩ [(r 2 + 8#64, 24), (r 10, 32), (d, 8 * cap)] G.fee
        fun q heap => q 10 = r 10 ∧
          SetBig G m heap [(d, 8 * cap)] (r 10) cap (x / 2 ^ (r 12).toNat))
  /-- `(*Int).Add` sets an integer that is zero to a sum. -/
  add : ∀ (S : Given) (r : Nat → Word) (m : Memory) (d d' : Word) (len cap len' cap' : Nat)
    (x y : Int), Ready G S r m [(r 2 + 8#64, 24), (r 10, 32)]
      [(r 11, 32), (d, 8 * cap), (r 12, 32), (d', 8 * cap')] G.deep G.fee →
    Owned G.p.readable G.p.writable 8 (r 10, 32) → Big m (r 10) 0 0 0 0 →
    Shown G.p.readable 8 (r 11, 32) → Shown G.p.readable 8 (d, 8 * cap) →
    Big m (r 11) d len cap x → 0 ≤ x → cap ≤ 4096 →
    Shown G.p.readable 8 (r 12, 32) → Shown G.p.readable 8 (d', 8 * cap') →
    Big m (r 12) d' len' cap' y → 0 ≤ y → cap' ≤ 4096 →
    Leads G.p G.lib ⟨0x1159e8#64, r, m⟩
      (Returned G ⟨0x1159e8#64, r, m⟩ [(r 2 + 8#64, 24), (r 10, 32)] G.fee fun q heap =>
        q 10 = r 10 ∧ SetBig G m heap [] (r 10) (max len len' + 5) (x + y))
  /-- `(*Int).Add` adds a number to an integer and stores the sum in the same
  integer. -/
  addSelf : ∀ (S : Given) (r : Nat → Word) (m : Memory) (d d' : Word)
    (len cap len' cap' : Nat) (x y : Int),
    Ready G S r m [(r 2 + 8#64, 24), (r 10, 32), (d', 8 * cap')] [(r 11, 32), (d, 8 * cap)]
      G.deep G.fee →
    r 12 = r 10 → Owned G.p.readable G.p.writable 8 (r 10, 32) →
    Owned G.p.readable G.p.writable 8 (d', 8 * cap') → Big m (r 10) d' len' cap' y → 0 ≤ y →
    cap' ≤ 4096 → Shown G.p.readable 8 (r 11, 32) → Shown G.p.readable 8 (d, 8 * cap) →
    Big m (r 11) d len cap x → 0 ≤ x → cap ≤ 4096 →
    Leads G.p G.lib ⟨0x1159e8#64, r, m⟩
      (Returned G ⟨0x1159e8#64, r, m⟩ [(r 2 + 8#64, 24), (r 10, 32), (d', 8 * cap')] G.fee
        fun q heap => q 10 = r 10 ∧
          SetBig G m heap [(d', 8 * cap')] (r 10) (max cap' (max len len' + 5)) (x + y))
  /-- `(*Int).Div` sets an integer that is zero to a quotient. -/
  div : ∀ (S : Given) (r : Nat → Word) (m : Memory) (d d' : Word) (len cap len' cap' : Nat)
    (x y : Int), Ready G S r m [(r 2 + 8#64, 24), (r 10, 32)]
      [(r 11, 32), (d, 8 * cap), (r 12, 32), (d', 8 * cap')] G.deep G.fee →
    Owned G.p.readable G.p.writable 8 (r 10, 32) → Big m (r 10) 0 0 0 0 →
    Shown G.p.readable 8 (r 11, 32) → Shown G.p.readable 8 (d, 8 * cap) →
    Big m (r 11) d len cap x → 0 ≤ x → cap ≤ 4096 →
    Shown G.p.readable 8 (r 12, 32) → Shown G.p.readable 8 (d', 8 * cap') →
    Big m (r 12) d' len' cap' y → 0 < y → cap' ≤ 4096 →
    Leads G.p G.lib ⟨0x115f08#64, r, m⟩
      (Returned G ⟨0x115f08#64, r, m⟩ [(r 2 + 8#64, 24), (r 10, 32)] G.fee fun q heap =>
        q 10 = r 10 ∧ SetBig G m heap [] (r 10) (len + 5) (x / y))
  /-- `(*Int).Div` divides an integer and stores the result in the same
  integer. -/
  divSelf : ∀ (S : Given) (r : Nat → Word) (m : Memory) (d d' : Word)
    (len cap len' cap' : Nat) (x y : Int),
    Ready G S r m [(r 2 + 8#64, 24), (r 10, 32), (d, 8 * cap)] [(r 12, 32), (d', 8 * cap')]
      G.deep G.fee →
    r 11 = r 10 → Owned G.p.readable G.p.writable 8 (r 10, 32) →
    Owned G.p.readable G.p.writable 8 (d, 8 * cap) → Big m (r 10) d len cap x → 0 ≤ x →
    cap ≤ 4096 → Shown G.p.readable 8 (r 12, 32) → Shown G.p.readable 8 (d', 8 * cap') →
    Big m (r 12) d' len' cap' y → 0 < y → cap' ≤ 4096 →
    Leads G.p G.lib ⟨0x115f08#64, r, m⟩
      (Returned G ⟨0x115f08#64, r, m⟩ [(r 2 + 8#64, 24), (r 10, 32), (d, 8 * cap)] G.fee
        fun q heap => q 10 = r 10 ∧
          SetBig G m heap [(d, 8 * cap)] (r 10) (max cap (len + 5)) (x / y))
  /-- `(*Int).mul` sets an integer that is zero to a product. X11 is zero, so
  the function takes its own scratch space. -/
  mul : ∀ (S : Given) (r : Nat → Word) (m : Memory) (d d' : Word) (len cap len' cap' : Nat)
    (x y : Int), Ready G S r m [(r 2 + 8#64, 32), (r 10, 32)]
      [(r 12, 32), (d, 8 * cap), (r 13, 32), (d', 8 * cap')] G.deep G.fee →
    r 11 = 0#64 → Owned G.p.readable G.p.writable 8 (r 10, 32) → Big m (r 10) 0 0 0 0 →
    Shown G.p.readable 8 (r 12, 32) → Shown G.p.readable 8 (d, 8 * cap) →
    Big m (r 12) d len cap x → cap ≤ 2048 →
    Shown G.p.readable 8 (r 13, 32) → Shown G.p.readable 8 (d', 8 * cap') →
    Big m (r 13) d' len' cap' y → cap' ≤ 2048 →
    Leads G.p G.lib ⟨0x115d08#64, r, m⟩
      (Returned G ⟨0x115d08#64, r, m⟩ [(r 2 + 8#64, 32), (r 10, 32)] G.fee fun _ heap =>
        SetBig G m heap [] (r 10) (len + len' + 5) (x * y))

end BtcLean.Impl.ISA.RV64.Go
