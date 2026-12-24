import BtcLean.Impl.ISA.X86.VerifyZeroKeySigAt
import BtcLean.Impl.ISA.X86.VerifyUnlockSigMemory

/-!
  # Pushing the helper link and arguments

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The linked writes preserve the signature, empty key and executable helper bytes.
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

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

open Eval.CheckSig (atCall atCallRead)

/-- The verifier's main vector and any live signature allocation survive the
setup even as it copies the occupied end into the interpreter frame. -/
theorem zeroKeySigCallStack (stack : ItemStack permissions live m sp array 4 items) :
    ItemStack permissions live (atCall m sp array) sp array 4 items := by
  apply stack.after
  · apply stack.header.after
    intro i hi
    exact atCallRead m array
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (sp - 40) 40 (sp + 1984#64) 24).field i 8 hi)
      ((DisjointRead.atOffsets sp (by decide) :
        DisjointRead (sp + 56) 8 (sp + 1984#64) 24).field i 8 hi)
      ((DisjointRead.atOffsets sp (by decide) :
        DisjointRead (sp + 178) 1 (sp + 1984#64) 24).field i 8 hi)
  intro a n clear
  exact atCallRead m array (clear _ _ (held (by decide))) (clear _ _ (held (by decide)))
    (clear _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
