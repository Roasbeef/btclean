import BtcLean.Impl.ISA.RV64.Chain.Go.Pool
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.ReorgFrame
import BtcLean.Impl.ISA.X86.Chain.ReorgSlots

/-!
  # The state of btcd's getReorganizeNodes between its loops on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The ranges that calls leave alone. -/
abbrev reorgHolds (u : Nat → Word) (i v D L : Word) : List (Word × Nat) :=
  (u 4, 8) :: (i + 56#64, 8) :: reorgWrites u i v D L

/-- The function `A` has started with the registers `u`. The list of the nodes to
detach is at `D`, and the list of those to attach at `L`. The last common node is
`f`. The rest may cost `e`. -/
structure ReorgState (G : Program) (S : Given) (A : Activation) (u : Nat → Word)
    (i v D L f : Word) (new : List (Word × Nat)) (e : Nat) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The function is running. -/
  now : Now G.base S A (u 4 + 18446744073709551520#64) (G.deep + 104) (reorgWrites u i v D L)
    (reorgHolds u i v D L) new e m
  /-- The registers and the saved words. -/
  mid : Midway G 88 u A.mem r m
  /-- The index still points to the same set of changed nodes. -/
  set : Same (i + 56#64, 8) A.mem m
  /-- The local variables. -/
  slots : ReorgSlots u i v D L f m

end BtcLean.Impl.ISA.X86.Chain
