import BtcLean.Impl.ISA.BlockImages.BtcdSigOpsAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.TokenizerAt
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The state of the function Next of btcd's script tokenizer on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given Now TokenizerAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The function Next runs for a caller with the registers `u` and the memory `start`. The
tokenizer at RAX has a script of `n` bytes at `d` and stands at `off`. -/
structure NextState (G : Program) (S : Given) (u : Nat → Word) (start : Memory) (d : Word)
    (cap n off : Nat) (r : Nat → Word) (m : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G.base S ⟨u 4, [(u 4 + 8#64, 8), (u 0, 88)], 2 * G.fee, start⟩
    (u 4 + 18446744073709551496#64) G.deep
    [(u 4 + 18446744073709551496#64, 120), (u 4 + 8#64, 8), (u 0, 88)]
    [(u 4 + 18446744073709551496#64, 120), (u 4 + 8#64, 8), (u 0, 88), (u 4, 8)] []
    (2 * G.fee) m
  /-- The function is loaded. -/
  code : Linked G.p BtcdSigOpsAMD64.image m
  /-- The registers and the saved words. -/
  mid : Midway G 112 u start r m
  /-- The tokenizer has not moved yet. -/
  at_ : TokenizerAt m (u 0) d cap n off

end BtcLean.Impl.ISA.X86.Chain
