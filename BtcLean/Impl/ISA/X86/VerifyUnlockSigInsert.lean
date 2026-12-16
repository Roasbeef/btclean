import BtcLean.Impl.ISA.X86.VerifyUnlockSigMark

/-!
  # First signature insertion on the live x86-64 stack

  The builder frame is below the existing EvalChecksig link.
  Thus the source vectors, the scriptCode copy and the destination
  stay outside all new writes.

  Checked claims:
  * The original loaded images include the called insert routine.
  * Both byte vectors, caller frames and empty script survive.
  * The actual referenced byte agrees with pushEncoding.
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

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before s z : State}

open Eval.Signature

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The same installation supplies the prevector helper reached
by all three signature lengths. -/
theorem Source.insertCode (start : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64PrevectorInsertBase coreAMD64PrevectorInsert m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact start.loaded
    (RV64.EngineWitness.Segment.mappedWith (i := imageIndex coreAMD64PrevectorInsertBase)
      (ordered small) rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)

/-- The first nested insertion with the original matching call and
the actual first byte of the independently encoded signature. -/
structure SignatureInsert (hash signature key : List UInt8) (array ptr address : Word)
    (v u entry s t z : State) : Prop where
  /-- The matched interpreter supplied the exact builder entry. -/
  start : AtSignatureBuilder hash signature key array ptr address v u entry s t
  /-- The builder reached this insertion by a checked trace. -/
  run : CheckedTrace permissions t z
  /-- The measured signature determines the arguments and return link. -/
  called : AtInsert builderSP signature.length t z
  /-- The same pin is mapped at the selected local copy. -/
  image : Mapped coreAMD64PrevectorInsertBase coreAMD64PrevectorInsert z.mem
  /-- The original caller script, loader and guard are live. -/
  source : Source hash z.mem
  /-- Both interpreter and verifier frames survive. -/
  caller : Caller z.mem
  /-- The stack still owns the two original allocations. -/
  stack : MainStack permissions live z.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The destination script initially has zero bytes. -/
  empty : readLE z.mem (z.regs 7 + 28) 4 = 0
  /-- The first insertion reads the actual head of the signature encoding. -/
  head : (Script.pushEncoding signature).head? = some (UInt8.ofBitVec (z.mem (z.regs 2)))
  /-- The direction flag is clear. -/
  direction : z.directionFlag = false

/-- The checked frame writes lie below both input scripts. The actual
next call continues at the first insertion with both input vectors. -/
theorem AtSignatureBuilder.insert
    (h : AtSignatureBuilder hash signature key array ptr address v u entry s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ z, SignatureInsert hash signature key array ptr address v u entry s t z := by
  obtain ⟨z, run, call⟩ := h.first bound
  have frame : Scan.Framed t.mem z.mem (builderSP - 8) 80 := by
    intro a n gap
    exact call.kept (gap.storeField 8 72 (by decide)) (fun i hi => le_trans (by decide) (gap i hi))
  have src : Source hash z.mem :=
    h.source.after fun a n external => frame _ _ (external.2.storeField 3792 80 (by decide))
  refine ⟨z, h, run, call, src.insertCode size, src, ?_, ?_, ?_, call.value bound, ?_⟩
  · exact h.caller.after fun a n _ gap _ _ _ => frame _ _ (gap.storeField 3792 80 (by decide))
  · apply h.stack.after
    · apply h.stack.header.after
      intro i hi
      exact frame _ _
        ((separate (by decide) (by decide) (by decide) :
          DisjointRead (builderSP - 8) 80 (sp + 1984#64) 24).field i _ hi)
    intro a n away
    exact frame _ _ (away _ _ (held (by decide)))
  · rw [call.args.1, frame]
    · exact h.emptySize
    rw [h.path.args.1]
    exact separate (by decide) (by decide) (by decide)
  exact run.direction.trans h.direction

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
