import BtcLean.Impl.ISA.X86.VerifyNullPopMatch
import BtcLean.Impl.ISA.X86.VerifyUnlockSigReads

/-!
  # Transporting the original script through the final read

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * The final reader and dispatch preserve the original interpreter source.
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

/-- The complete external locking-script view survives each step. -/
theorem nullSigSource [supplied : Core.CallerMemory (BitVec 64)] (keep : SigReads m heap) (start
  : NullSource hash m) : NullSource hash heap := by
  apply start.after
  intro a n safe
  have body := safe.1.2.2.1
  exact keep a n safe.1.1 safe.2 (body.storeField 100 4 (by decide))
    (body.storeField 108 4 (by decide)) (body.storeField 180 4 (by decide))
    (body.storeField 184 8 (by decide)) (body.storeField 288 24 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
