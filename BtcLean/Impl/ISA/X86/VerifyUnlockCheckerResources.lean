import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerRelease

/-!
  # Live regions at the CHECKSIG input releases

  Both vector allocations are known at the earlier CHECKSIG dispatch.
  The reader is empty but still owns its full capacity. The array
  does not shrink when either input is consumed.

  Checked claims:
  * The key lies outside the reader, full array and signature.
  * The signature lies outside the reader and full array.
  * Both the reader and full array survive the input releases.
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

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool} {ok : Bool}

/-- The two original payloads are safe to delete in last-in order,
leaving the full reader and physical stack allocations live. -/
theorem CheckerExit.resources
    (h : CheckerExit hash signature key ptr address array v u done copy ok deep) :
    DataAllocation (releaseLive array [(ptr, signature)]) permissions address key.length ∧
    DataAllocation (releaseLive array []) permissions ptr signature.length ∧
    DataAllocation (withRegion live array 96) permissions (reader 20) 20 ∧
    DataAllocation live permissions array 96 := by
  obtain ⟨_, _, bound, _, _⟩ := h.preserved
  obtain ⟨_, _, _, _, _, atSig⟩ := bound.start.via
  have space := atSig.read.space
  obtain ⟨both, slots, _⟩ :=
    h.stack.storage.2.1.withReader h.stack.storage.2.2 space
  have full := both.extended slots
  have disj := full.head.2.apart (full.tail.span List.mem_cons_self)
  have last := Core.StackItems.extendFresh full.tail.head.2 disj
  refine ⟨?_, ?_, Core.StackItems.restrictFresh space ?_,
    Core.StackItems.restrictFresh h.stack.storage.2.2 (fun _ a => .inl a)⟩
  · unfold releaseLive
    rw [← Core.StackItems.withItems_region,
      show [(ptr, signature)] = [] ++ [(ptr, signature)] from rfl,
      Core.StackItems.withItems_append]
    exact last
  · unfold releaseLive
    rw [← Core.StackItems.withItems_region, Core.StackItems.withItems_nil]
    exact Core.StackItems.restrictFresh full.head.2 fun _ a => .inl a
  · intro x hx
    rcases hx with a | b
    · exact .inl (.inl a)
    exact .inr b

/-- The saved main stack address still names the interpreter stack
after the transaction checker and the helper's normal return. -/
theorem CheckerExit.main
    (h : CheckerExit hash signature key ptr address array v u done copy ok deep) :
    readLE done.mem (sp + 160#64) 8 = sp + 1984#64 := by
  obtain ⟨_, _, bound, keep, _⟩ := h.preserved
  rw [keep.read _ _ (held (by decide))
      (by cases deep <;> exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), bound.start.fields.main]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
