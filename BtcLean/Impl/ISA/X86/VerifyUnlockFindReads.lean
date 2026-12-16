import BtcLean.Impl.ISA.X86.VerifyUnlockFindReach
import BtcLean.Impl.ISA.X86.EvalDeletionEntry

/-!
  # Preserving both scripts and the caller during deletion

  The helper stores the original script pointer at +16. The low
  16 bytes, the reader's frame below RSP and the local area
  starting at +24 can change without touching the pointer, guard,
  six saved registers or return address.

  Checked claims:
  * Both input objects survive stores confined to those regions.
  * The caller frame survives the initial cursor, size and buffer stores.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

/-- These reads exclude the local scratch areas on either side of
the saved input pointer, including the nested reader's frame. -/
def FindReads (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead findScratch 112 a n → DisjointRead (findSP + 24) 96 a n →
    readLE heap a n = readLE m a n

/-- The same excluded regions suffice across two successive effects. -/
theorem FindReads.trans (a : FindReads m heap) (b : FindReads heap heap') :
    FindReads m heap' :=
  fun p k lo hi => (b p k lo hi).trans (a p k lo hi)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both scripts and all linked images are outside the helper scratch. -/
theorem FindReads.inputs (h : FindReads m heap) (input : FindObjects hash signature buffer m)
    (size : hash.length = 20) : FindObjects hash signature buffer heap := by
  apply input.afterFrame size
  intro a k apart
  exact h _ _ (apart.storeField 0 112 (by decide)) (apart.storeField 120 96 (by decide))

omit supplied in
/-- The saved input, guard, caller registers and return word are outside
the nested frame and the two local write regions. -/
theorem FindReads.saved (h : FindReads m heap) (saved : FindSaved r m) : FindSaved r heap := by
  unfold FindSaved at *
  unfold FindReads at h
  simpa (disch := apply separate <;> decide) only [h] using saved

omit supplied in
/-- The aligned result, initial cursor, spilled count and current
destination are all inside the permitted frame. -/
theorem FindReads.start (m : Memory) :
    FindReads m (loopMemory (started m findSP scriptCode) findSP) := by
  intro a k lo hi
  erw [loopMemory, (hi.storeField 0 8 (by decide)).read_store,
    (lo.storeField 104 4 (by decide)).read_store, started,
    (hi.storeField 48 8 (by decide)).read_store,
    (hi.storeField 80 8 (by decide)).read_store,
    (hi.storeField 72 8 (by decide)).read_store,
    (hi.storeField 64 8 (by decide)).read_store,
    (hi.storeField 56 8 (by decide)).read_store]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
