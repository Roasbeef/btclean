import BtcLean.Impl.ISA.X86.Chain.Go.Runtime

/-!
  # The copy of a slice of pointers by the Go runtime on x86-64

  The built-in function `copy` calls `typedslicecopy` for elements that have
  pointers. It first tells the garbage collector about the pointers if this is
  necessary. Then it copies the bytes.

  The definition is the theorem that a proof of the machine code of the
  function would give.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `typedslicecopy` copies `n` elements of the size `e`. RAX has their type,
RBX and RCX are the target, and RDI and RSI the source. The target has room for
all elements of the source. -/
def SliceCopy (G : Program) : Prop :=
  ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (e n room : Nat),
    Ready G S r m [(r 4 + 8#64, 40), (r 3, e * n)] [(r 7, e * n)] G.deep 0 →
    Within S.I (r 0, 48) → readLE S.start (r 0) 8 = BitVec.ofNat 64 e →
    r 1 = BitVec.ofNat 64 room → r 6 = BitVec.ofNat 64 n → n ≤ room → room < 2 ^ 32 →
    e * n < 2 ^ 32 → Owned (reads G.p) (writes G.p) 8 (r 3, e * n) →
    Shown (reads G.p) 8 (r 7, e * n) →
    Leads G.p G.lib ⟨0x486b80#64, r, f, m, fs⟩
      (Returned G ⟨0x486b80#64, r, f, m, fs⟩ [(r 4 + 8#64, 40), (r 3, e * n)] 0 fun _ heap =>
        Copy m heap (r 3) (r 7) (e * n))

end BtcLean.Impl.ISA.X86.Go
