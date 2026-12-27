import BtcLean.Impl.ISA.BlockImages.BtcdSigOpsAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.TokenizerAt
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The state of btcd's loop over the opcodes of a script on x86-64

  The function `countSigOpsV0` has its tokenizer in its frame. It also keeps there the count
  and the last opcode.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now TokenizerAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The function `countSigOpsV0` runs for a caller with the registers `u` and the memory
`start`. The tokenizer has a script of `n` bytes at `d` and stands at `off`. -/
structure CountState (G : Program) (S : Given) (u : Nat → Word) (start : Memory) (d : Word)
    (accurate : Bool) (cap n off : Nat) (r : Nat → Word) (m : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G.base S ⟨u 4, [(u 4 + 8#64, 32)], 2 * G.fee, start⟩
    (u 4 + 18446744073709551488#64) (G.deep + 120)
    [(u 4 + 18446744073709551488#64, 128), (u 4 + 8#64, 32)]
    [(u 4 + 18446744073709551488#64, 128), (u 4 + 8#64, 32), (u 4, 8)] [] (2 * G.fee) m
  /-- The functions are loaded. -/
  code : Linked G.p BtcdSigOpsAMD64.image m
  /-- The registers and the saved words. -/
  mid : Midway G 120 u start r m
  /-- Whether the keys of a multisignature count by their number. -/
  precise : readLE m (u 4 + 32#64) 1 = if accurate then 1#64 else 0#64
  /-- The tokenizer. -/
  at_ : TokenizerAt m (u 4 + 18446744073709551520#64) d cap n off

end BtcLean.Impl.ISA.X86.Chain
