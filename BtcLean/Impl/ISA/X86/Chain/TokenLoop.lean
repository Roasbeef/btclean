import BtcLean.Impl.ISA.BlockImages.BtcdScriptAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdSigOpsAMD64
import BtcLean.Impl.ISA.RV64.Chain.TokenLoop
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # Loops over the opcodes of a script on x86-64

  A function of btcd that walks over a script has its tokenizer in its frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given Now TokenizerAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go
open Wide

/-- A function runs for a caller with the registers `u` and the memory `start`. It has `n` bytes of
stack, and `sp` is the address of the lowest of its `size` bytes. It may write to `w` bytes for its
arguments. The tokenizer at `t` has a script of `len` bytes at `d` and stands at `off`. -/
structure TokenLoop (G : Program) (S : Given) (u : Nat → Word) (start : Memory) (sp t : Word)
    (n size w depth : Nat) (d : Word) (cap len off : Nat) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The storage of the function. -/
  now : Now G.base S ⟨u 4, [(u 4 + 8#64, w)], 2 * G.fee, start⟩ sp depth
    [(sp, size), (u 4 + 8#64, w)] [(sp, size), (u 4 + 8#64, w), (u 4, 8)] [] (2 * G.fee) m
  /-- The functions of the tokenizer are loaded. -/
  tokens : Linked G.p BtcdSigOpsAMD64.image m
  /-- This function is loaded. -/
  code : Linked G.p BtcdScriptAMD64.image m
  /-- The registers and the saved words. -/
  mid : Midway G n u start r m
  /-- The tokenizer. -/
  at_ : TokenizerAt m t d cap len off

end BtcLean.Impl.ISA.X86.Chain
