import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime

/-!
  # The copy of a slice of pointers by the Go runtime on RV64

  The built-in function `copy` calls `typedslicecopy` for elements that have
  pointers. It first tells the garbage collector about the pointers if this is
  necessary. Then it copies the bytes.

  The definition is the theorem that a proof of the machine code of the
  function would give.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `typedslicecopy` copies `n` elements of the size `e`. X10 has their type,
X11 and X12 are the target, and X13 and X14 the source. The target has room for
all elements of the source. -/
def SliceCopy (G : Program) : Prop :=
  ∀ (S : Given) (r : Nat → Word) (m : Memory) (e n room : Nat),
    Ready G S r m [(r 2 + 8#64, 40), (r 11, e * n)] [(r 13, e * n)] G.deep 0 →
    Within S.I (r 10, 48) → readLE S.start (r 10) 8 = BitVec.ofNat 64 e →
    r 12 = BitVec.ofNat 64 room → r 14 = BitVec.ofNat 64 n → n ≤ room → room < 2 ^ 32 →
    e * n < 2 ^ 32 → Owned G.p.readable G.p.writable 8 (r 11, e * n) →
    Shown G.p.readable 8 (r 13, e * n) →
    Leads G.p G.lib ⟨0x7ad80#64, r, m⟩
      (Returned G ⟨0x7ad80#64, r, m⟩ [(r 2 + 8#64, 40), (r 11, e * n)] 0 fun _ heap =>
        Copy m heap (r 11) (r 13) (e * n))

end BtcLean.Impl.ISA.RV64.Go
