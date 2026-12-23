import BtcLean.Impl.ISA.RV64.VerifyZeroKeyRelease
import BtcLean.Impl.ISA.RV64.VerifyVectorStackControl

/-!
  # Publishing the digest over a null top slot

  Checked claims:
  * The third header points to the complete twenty-byte digest.
  * The original caller and loop fields survive publication.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)
open Core.StackItems (withItems withRegion restrictFresh Contents)

/-- The third vector contains the full digest and owns precisely
twenty bytes after publication and release of the source. -/
theorem EmptyCopied.third (run : EmptyCopied ptr address array fresh signature key out u)
    (back : Released u t) :
    Core.Output.Holds t.mem (headers 4 + 48) (payload 2) (payload 2 + 20)
      (Hash160.hash160 key) := by
  obtain ⟨rfl, _, same⟩ := run.kept
  have keptHead : Span (retained ptr address (headers 4) signature key) (headers 4) 96 :=
    regionSpan _ (by decide)
  have h : Core.Output.Header u.mem (headers 4 + 48) (payload 2) (payload 2)
      (payload 2 + 20) :=
    reservedHeader.after fun i hi =>
      same.read ((keptHead.field 48 24 (by decide)).field i 8 hi)
  rw [back.effect.2.2, published]
  constructor
  · rw [Hash160.hash160_length]
    have gap : DisjointRead (sp + 64) 8 (headers 4 + 48) 24 := away (by decide)
    apply (h.setFinish (payload 2 + 20)).after
    exact fun i hi => (gap.field i 8 hi).read_store ..
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, bytes⟩ := run
  have gap : DisjointRead (sp + 64) 8 (payload 2) 20 := away (by decide)
  have slot : DisjointRead (headers 4 + 56) 8 (payload 2) 20 := away (by decide)
  intro i hi
  have fit : i < 20 := by simpa only [Hash160.hash160_length] using hi
  have first : Framed u.mem (store64 u.mem (headers 4 + 56) (payload 2 + 20))
      (headers 4 + 56) 8 := fun _ _ g => g.read_store ..
  have last : Framed (store64 u.mem (headers 4 + 56) (payload 2 + 20)) (published u.mem)
      (sp + 64) 8 := fun _ _ g => g.read_store ..
  exact (last.byte gap fit).trans ((first.byte slot fit).trans (bytes i hi))

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp away)

variable {signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open BtcLean.Impl.ISA.SpendImages

/-- Publishing the third vector restores the stack's three-item
depth, with the same begin pointer and four-item capacity. -/
theorem EmptyCopied.vectorHeader (run : EmptyCopied ptr address array fresh signature key out u)
    (back : Released u t) (done : VectorHashed signature key ptr address array fresh out) :
    Core.Output.Header t.mem (sp + 56) array (array + 72) (array + 96) := by
  obtain ⟨rfl, _, _⟩ := run.kept
  obtain ⟨_, _, _, _, _, _, _, dst, stack⟩ := done
  have h := stack.header
  rw [dst] at h
  refine ⟨?_, ?_, ?_⟩
  · exact (run.priorRead back (keepLow (VerifySequenceFixture.kept (by decide)))
      (away (by decide)) (away (by decide))).trans h.1
  · rw [back.effect.2.2, published]
    exact readLE_store64 ..
  exact (run.priorRead back (keepLow (VerifySequenceFixture.kept (by decide)))
    (away (by decide)) (away (by decide))).trans h.2.2

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)

open VerifySequenceFixture (live)
variable {signature key : List UInt8} {ptr address array fresh : Word} {x u t : State}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (headers payload)
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (withItems withRegion restrictFresh)

/-- The digest occupies the third slot, the signature and key
are unchanged and the entire array is still owned by the caller. -/
theorem EmptyCopied.vectorAppend (run : EmptyCopied ptr address array fresh signature key out u)
    (back : Released u t) (done : VectorHashed signature key ptr address array fresh out) :
    Eval.Payload.Initial.Entries permissions live t.mem array 4
      [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)] := by
  obtain ⟨rfl, _, _⟩ := run.kept
  obtain ⟨holds, own, slots⟩ := run.vectorEarlier back done
  have item := run.third back
  obtain ⟨_, _, alloc, _⟩ := run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space, _⟩ := alloc
  let items := [(ptr, signature), (address, key)]
  have sized : Core.Heap.Fresh (withRegion (withItems live items) (headers 4) 96)
      permissions.readable permissions.writable 0 0 (payload 2) (Hash160.hash160 key).length := by
    rw [Hash160.hash160_length]
    exact restrictFresh space fun x h => h.imp_left (Core.StackItems.mono (fun _ hh => .inl hh))
  refine ⟨holds.append (Core.StackItems.headersOfReads fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) ?_, own.appendWithArray (by rw [Hash160.hash160_length]; decide)
    slots sized⟩
  rw [Hash160.hash160_length]
  exact item

/-- The checked return from HASH160 includes the linked copy,
the local deallocation and the complete stack at the depth test. -/
def EmptyStacked (ptr address array fresh : Word) (signature key : List UInt8)
    (out t : State) : Prop :=
  (∃ u, EmptyCopied ptr address array fresh signature key out u ∧ Released u t) ∧
  t.pc = coreRV64EvalScriptBase + 460 ∧ LoopRegs out.regs t.regs ∧
  Core.Output.Header t.mem (sp + 56) array (array + 72) (array + 96) ∧
  Eval.Payload.Initial.Entries permissions live t.mem array 4
    [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]

/-- Each copy followed by its source release reaches the stack
check with the original signature, key and their new digest. -/
theorem EmptyCopied.vectorStacked (run : EmptyCopied ptr address array fresh signature key out u)
    (back : Released u t) (done : VectorHashed signature key ptr address array fresh out) :
    EmptyStacked ptr address array fresh signature key out t := by
  refine ⟨⟨u, run, back⟩, back.effect.1, ?_, run.vectorHeader back done, run.vectorAppend back done⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, loop, _⟩ := run
  exact fun j hj => (back.effect.2.1 j hj).trans (loop j hj)

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

open VerifySequenceFixture (kept live)
variable {signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages

/-- The caller's live control words also survive the pop,
reallocation, memmove and release of the local vector. -/
theorem EmptyStacked.control {flags : Word}
    (run : EmptyStacked ptr address array fresh signature key out t)
    (ctrl : LoopData out.mem flags) : LoopData t.mem flags := by
  obtain ⟨u, copied, back⟩ := run.1
  apply ctrl.after
  intro i hi
  have upper : DisjointRead (sp + 64) 8 (child sp) 352 := away (by decide)
  have slot : DisjointRead (headers 4 + 48) 24 (child sp) 352 := away (by decide)
  have held : Span live (child sp) 352 := kept (by decide)
  exact copied.priorRead back (keepLow (held.field i 8 hi))
    (upper.field i 8 hi) (slot.field i 8 hi)

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
