import BtcLean.Impl.ISA.X86.VerifyUnlockPopRelease

/-!
  # The live frame after the successful comparison

  The popstack frame lies below the caller link. Neither its three
  stores nor the updated end in the main header affects the saved
  registers or the next token's data.

  Checked claims:
  * `BooleanRelease.caller` preserves both return frames.
  * `BooleanRelease.reads` preserves the locking frame and external reads.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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

open Eval.Equal (afterPop afterPopRead)
variable {t : State}

/-- Reads outside the scratch space and the occupied end survive the
linked popstack path and the concrete sized-delete response. -/
theorem BooleanRelease.read (h : BooleanRelease signature key array ptr address t back)
    (lo : DisjointRead (scratchAt (sp - 8)) 4104 a n)
    (hi : DisjointRead (sp + 1992#64) 8 a n) :
    readLE back.mem a n = readLE t.mem a n := by
  obtain ⟨pop, req, call, deletion, _, _, _, _, mem⟩ := h.via
  rw [mem, deletion.mem]
  have gap : DisjointRead (sp - 48) 40 a n := lo.storeField 4056 40 (by decide)
  have head : DisjointRead (sp + 1984#64 + 8) 8 a n := hi
  rw [afterPopRead gap head]
  rw [call.mem]
  exact (lo.storeField 4096 8 (by decide)).read_store _ _

/-- Both original sets of saved registers and links survive. -/
theorem BooleanRelease.caller (h : BooleanRelease signature key array ptr address t back)
    (prior : Caller t.mem) : Caller back.mem := by
  apply prior.after
  exact fun _ _ _ lo _ head _ => h.read lo (head.storeField 8 8 (by decide))

/-- Every external read and the interpreter's complete local frame
survive removal of the matching Boolean. -/
theorem BooleanRelease.reads (h : BooleanRelease signature key array ptr address t back)
    (prior : ComparedReads v.mem t.mem) : ComparedReads v.mem back.mem := by
  refine ⟨fun _ _ safe => (h.read safe.2 (safe.1.2.2.1.storeField 1992 8 (by decide))).trans
    (prior.1 _ _ safe), ?_⟩
  intro off k fit
  have lo : DisjointRead (scratchAt (sp - 8)) 4104 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  have hi : DisjointRead (sp + 1992#64) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  refine Eq.trans ?_ (prior.2 _ _ fit)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    h.read (lo.field off.toNat k fit) (hi.field off.toNat k fit)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
