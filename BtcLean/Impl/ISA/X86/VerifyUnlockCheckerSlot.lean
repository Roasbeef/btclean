import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerFilled

/-!
  # The null stack slot for a false signature

  Only the stack end and the first physical header are written
  during publication. Null data therefore needs no allocation.

  Checked claims:
  * The stack has one occupied slot, with all three pointers null.
  * Both caller frames and the complete loop state survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}
variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- Publishing the empty result overwrites only the first free slot
and the occupied end of the main vector. -/
theorem falseRead (m : Memory) {a : Word} {k : Nat}
    (slot : DisjointRead array 24 a k)
    (endPtr : DisjointRead (sp + 1984#64 + 8) 8 a k) :
    readLE (falseMemory m array) a k = readLE m a k := by
  have endData : DisjointRead (array + 8) 8 a k := slot.storeField 8 8 (by decide)
  rw [falseMemory, Eval.Equal.published, endPtr.read_store, endData.read_store,
    initializedFrame _ _ _ _ slot]

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The main header has one occupied entry and retains capacity
four. That entry is the canonical empty vector for false. -/
theorem ConsumedInputs.falseSlot
    (h : ConsumedInputs hash signature key ptr address array v u done t copy deep) :
    Core.Output.Header (falseMemory t.mem array) (sp + 1984#64) array
      (array + 24) (array + 96#64) ∧
    Core.Output.Header (falseMemory t.mem array) array 0 0 0 := by
  have gap : DisjointRead array 24 (sp + 1984#64) 24 := h.apart (held (by decide))
  have item := Eval.Payload.spareInitial (StackCopy.cleared t.mem array) array 0 0
  constructor
  · apply Core.Output.Header.setFinish
    apply h.head.after
    intro i hi
    erw [(gap.storeField 8 8 (by decide) |>.field i 8 hi).read_store]
    exact initializedFrame _ _ _ _ (gap.field i 8 hi)
  apply (item.setFinish 0).after
  exact fun i hi => ((gap.flip.storeField 8 8 (by decide)).field i 8 hi).read_store _ _

/-- The original caller saves and return links survive publication. -/
theorem ConsumedInputs.callerAfter
    (h : ConsumedInputs hash signature key ptr address array v u done t copy deep) :
    Caller (falseMemory t.mem array) :=
  h.caller.after fun _ _ area _ _ main _ =>
    falseRead _ (h.apart area) (main.storeField 8 8 (by decide))

/-- The loop state and external reads retain their values from
the moment the signature helper returned. -/
theorem ConsumedInputs.readAfter
    (h : ConsumedInputs hash signature key ptr address array v u done t copy deep) :
    ComparedReads done.mem (falseMemory t.mem array) := by
  refine ⟨fun _ _ safe => (falseRead _ (h.apart safe.1.1)
    (safe.1.2.2.1.storeField 1992 8 (by decide))).trans (h.reads.1 _ _ safe), ?_⟩
  intro off k fit
  have main : DisjointRead (sp + 1984#64 + 8) 8 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  have span : Span live sp 1856 := held (by decide)
  refine Eq.trans ?_ (h.reads.2 _ _ fit)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    falseRead t.mem (h.apart (span.field off.toNat k fit)) (main.field off.toNat k fit)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
