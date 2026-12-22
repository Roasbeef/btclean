import BtcLean.Impl.ISA.X86.VerifyNullSigAt
import BtcLean.Impl.ISA.X86.VerifyUnlockSigMemory

/-!
  # Pushing the helper link and arguments

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * The linked writes preserve the null signature, key and executable helper bytes.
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

open Eval.CheckSig (atCall atCallRead)

/-- The script and all static images survive the checked call setup. -/
theorem NullSource.sigCall [supplied : Core.CallerMemory (BitVec 64)] (start : NullSource hash
  m) (array : Word) :
    NullSource hash (atCall m sp array) := by
  apply start.after
  intro a n safe
  have body := safe.1.2.2.1
  exact atCallRead m array (safe.2.storeField 4064 40 (by decide))
    (body.storeField 56 8 (by decide)) (body.storeField 178 1 (by decide))

/-- The verifier's main vector and the live key allocation survive the
setup even as it copies the occupied end into the interpreter frame. -/
theorem nullSigCallStack (stack : ItemStack permissions live m sp array 4 items) :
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

/-- The reached external frame supplies the concrete EvalChecksig image. -/
theorem NullSource.checkSigCode [supplied : Core.CallerMemory (BitVec 64)] {deep : Bool} (start
  : NullSource hash m deep) (size : hash.length = 20) :
    Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact start.loaded
    (RV64.EngineWitness.Segment.mappedWith (i := imageIndex coreAMD64EvalCheckSigBase)
      (ordered small) rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
