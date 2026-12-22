import BtcLean.Impl.ISA.X86.VerifyNullProgram
import BtcLean.Impl.ISA.X86.VerifyUnlockSigBuilt

/-!
  # The null-signature caller and the builder

  The caller retains a null signature and a separately allocated public key.

  Checked claims:
  * The caller supplies the complete linked builder text.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable {s : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The same source of the script and interpreter images supplies
the pinned CScript signature builder. -/
theorem NullSource.builderCode (start : NullSource hash m) (size : hash.length = 20) :
    Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact start.loaded
    (RV64.EngineWitness.Segment.mappedWith (i := imageIndex coreAMD64BuildSignatureScriptBase)
      (ordered small) rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
