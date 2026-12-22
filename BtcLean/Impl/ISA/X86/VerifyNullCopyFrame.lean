import BtcLean.Impl.ISA.X86.VerifyNullCopyPath
import BtcLean.Impl.ISA.X86.VerifySavedPairCopyFrame

/-!
  # The caller frame after copying the locking script

  The caller retains a null signature and a separately allocated public key.

  Checked claims:
  * The copy keeps the null vector and original public key in the active array.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Scan (Framed)
variable {items : Core.StackItems.Items}

/-- The original input and static script and helper images survive
the frame setup and the nested call. -/
theorem CopyPath.nullSource [supplied : Core.CallerMemory (BitVec 64)] (path : CopyPath s t)
  (src : NullSource hash s.mem) :
    NullSource hash t.mem :=
  src.after fun a n external => path.frame _ _ (external.2.storeField 3872 192 (by decide))
/-- Both slots, their headers and the actual four-slot allocation
survive the argument setup. -/
theorem CopyPath.withNull (path : CopyPath s t)
    (stack : ItemStack permissions live s.mem sp array 4 items) :
    ItemStack permissions live t.mem sp array 4 items := by
  apply stack.after
  · apply stack.header.after
    intro i hi
    exact path.frame _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (helperSP - 8) 192 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact path.frame _ _ (away _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
