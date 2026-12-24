import BtcLean.Impl.ISA.X86.VerifyZeroKeyBooleanRelease
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanFailure

/-!
  # The stack during a comparison failure

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The failure status and link stores do not change the first two occupied slots.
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

open BtcLean.Impl.Btcd.RiscV (storeLE)

/-- The active prefix remains allocated, ordered and unchanged. -/
theorem failedZeroKeyStack (stack : Eval.Payload.Initial.Entries permissions live m array 4 items)
    (fits : items.length ≤ 4) :
    Eval.Payload.Initial.Entries permissions live (failedMemory m) array 4 items := by
  obtain ⟨contents, owned, slots⟩ := stack
  have keep (a : Word) (n : Nat) (away : ∀ b k, Span live b k → DisjointRead b k a n) :
      readLE (failedMemory m) a n = readLE m a n :=
    failedRead m (away _ _ (held (by decide))) (away _ _ (held (by decide)))
  refine ⟨contents.after (Core.StackItems.headersOfReads ?_)
    (owned.protectedReads (fun _ _ _ => keep _ _)), owned, slots⟩
  intro i n bound
  exact keep _ _ fun _ _ span => (slots.apart (prior items span)).flip.field i n (by omega)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
