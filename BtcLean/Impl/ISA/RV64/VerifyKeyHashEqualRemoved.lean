import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteAt
import BtcLean.Impl.ISA.RV64.EvalPayloadSequencePop

/-!
  # The two RV64 equality operand releases

  Both outcomes drop the top two operands while keeping the
  original signature and public key in the same allocation.

  Checked claims:
  * The linked sized deletes use the actual pointers and capacities.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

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

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

/-- The interpreter deletes the commitment and digest in order.
Both links and the unchanged equality bit survive the two calls.
Only the end of the caller's stack changes in memory. -/
def PairRemoved (array : Word) (s t : State) : Prop :=
  (∃ u, DeleteAt (payload 3) 20 (coreRV64EvalScriptBase + 6228) s u ∧
    DeleteAt (payload 2) 20 (coreRV64EvalScriptBase + 6270) u t) ∧
  t.pc = coreRV64EvalScriptBase + 6270 ∧ t.regs 8 = s.regs 8 ∧
  DepthRegs s.regs t.regs ∧ t.mem = popped s.mem array

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Each comparison outcome follows the same two checked release
paths on the commitment and the digest that were compared. -/
theorem Compared.remove {ctx : LoopFrame}
    (seen : Compared hash signature key ptr address array s ctx)
    (size : hash.length = 20) : ∃ t, PairRemoved array s t := by
  obtain ⟨pc, _, start, stop, _, _, _, state⟩ := seen
  obtain ⟨_, dst, _, regs⟩ := state.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  have slots := state.store.contents.2.2
  have align : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have gap : DisjointRead (sp + 64) 8 array 96 :=
    (slots.apart (prior _ (ctx.span (by decide)))).flip
  obtain ⟨digest, literal⟩ := state.pair size
  obtain ⟨image, ex⟩ := state.image.interpreter size
  obtain ⟨a, firstPath, site, link, arg, len, bit, saved, mem⟩ :=
    popCommitment image ex head start stop slots.1.2.1 align gap literal
  rw [← pc] at firstPath
  have first := state.image.deleteAt (length := 20) size firstPath site link (by decide)
    ((saved.1 2 (by decide)).trans top) arg (by decide) len
  have loaded := firstPath.mapped image ex.2
  rw [mem] at loaded
  obtain ⟨b, path, target, ret, buf, count, prior, keep, effect⟩ :=
    popDigest (r := a.regs) loaded ex ((saved.1 9 (by decide)).trans head)
      state.store.header.1 slots.1.2.1 align gap digest
  rw [← link, ← mem] at path
  have second := (first.image state.image).deleteAt (length := 20) size path target ret
    (by decide) ((keep.1 2 (by decide)).trans ((saved.1 2 (by decide)).trans top))
    buf (by decide) count
  exact ⟨⟨b.regs 1, b.regs, b.mem⟩, ⟨_, first, second⟩, ret, prior.trans bit,
    saved.trans keep, effect⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
