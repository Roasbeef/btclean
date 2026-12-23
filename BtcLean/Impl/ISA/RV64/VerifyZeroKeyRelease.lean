import BtcLean.Impl.ISA.RV64.VerifyZeroKeyCopyReads
import BtcLean.Impl.ISA.RV64.VerifyVectorStacked

/-!
  # Releasing the local digest after the null copy

  Checked claims:
  * The linked copy reaches the actual digest deletion.
  * Both original slots and payload bytes survive the return.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex)

variable {r : Nat → Word}
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every reached copy publishes the stack ends and releases
the actual twenty-byte reader allocation before the stack check. -/
theorem EmptyCopied.vectorReleaseFrom
    (run : EmptyCopied ptr address array fresh signature key out u)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (done : VectorHashed signature key ptr address array fresh out) :
    ∃ t, Released u t := by
  obtain ⟨loaded, ax⟩ :=
    origin.code size .delete (imageIndex coreRV64SizedDeleteBase) rfl (by decide +kernel)
  obtain ⟨finish, cap⟩ := run.vectorEnds done
  obtain ⟨_, top, _, _, image, ex, _, _, stack⟩ := done
  have mapped := run.mapped (VerifySequenceFixture.kept (by decide +kernel))
    (away (by decide +kernel)) (away (by decide +kernel)) image
  have callee := run.mapped (VerifySequenceFixture.kept (by decide +kernel))
    (away (by decide +kernel)) (away (by decide +kernel)) loaded
  have arr := run.kept.1
  have write := stack.contents.2.2.2.1
  rw [arr] at write
  obtain ⟨_, _, _, _, _, _, _, pc, dst, slot, len, src, loop, _⟩ := run
  have s2 := (loop 2 (by decide)).trans top
  obtain ⟨call, path, target, link, arg, size, same, effect⟩ :=
    publishCall mapped ex s2 ((loop 9 (by decide)).trans origin.stack) dst slot len src
      write finish cap
  rw [← pc] at path
  obtain ⟨next, tail, check, regs, mem⟩ :=
    resumeAfterDelete (r := call.regs) (path.mapped mapped ex.2) ex
  rw [← link] at tail
  refine ⟨next, call, ⟨call.regs 1, call.regs, call.mem⟩, path, target, ?_, ?_, link,
    (same 2 (by decide)).trans s2, by decide, arg, by decide, size, effect,
    VerifySequencePool.atDelete target, link, tail, check, ?_, mem.trans effect⟩
  · rw [target]
    exact path.mapped callee ax.2
  · rw [target]
    exact ax
  rw [regs]
  exact same

end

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
open Core.StackItems (Owned withItems withRegion restrictFresh Contents)

/-- The original data and headers remain live while Core replaces
the null key slot with the digest. -/
theorem EmptyCopied.priorRead {a : Word} {n : Nat}
    (run : EmptyCopied ptr address array fresh signature key out u) (back : Released u t)
    (held : Span (retained ptr address array signature key) a n)
    (stack : DisjointRead (sp + 64) 8 a n)
    (slot : DisjointRead (headers 4 + 48) 24 a n) :
    readLE t.mem a n = readLE out.mem a n :=
  (back.read stack slot).trans (run.read held stack slot)

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

open VerifySequenceFixture (live)
variable {signature key : List UInt8} {ptr address array fresh : Word} {x u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (regionSpan)
open Core.StackItems (withItems restrictFresh Contents)

/-- The first two slots and any owned payloads survive both the
pop of the copied key and the replacement stores. -/
theorem EmptyCopied.vectorEarlier (run : EmptyCopied ptr address array fresh signature key out u)
    (back : Released u t) (done : VectorHashed signature key ptr address array fresh out) :
    Eval.Payload.Initial.Entries permissions live t.mem array 4 [(ptr, signature), (address,
      key)] := by
  obtain ⟨rfl, _, _⟩ := run.kept
  obtain ⟨_, _, _, _, _, _, _, _, stack⟩ := done
  let items := [(ptr, signature), (address, key)]
  obtain ⟨all, owned, slots⟩ := stack.contents
  have own := Core.StackItems.Backed.prefix (items := items) (rest := [(fresh, key)]) owned
  have space := restrictFresh slots (more := withItems live items)
    (fun x h => by
      change withItems live (items ++ [(fresh, key)]) x
      rw [Core.StackItems.withItems_append]
      exact .inl h)
  have holds : Contents out.mem (headers 4) items := by
    intro i hi
    have fit : i < (items ++ [(fresh, key)]).length := by simp; omega
    change Contents out.mem (headers 4) (items ++ [(fresh, key)]) at all
    have original := all i fit
    rw [List.getElem_append_left hi] at original
    exact original
  refine ⟨holds.after (Core.StackItems.headersOfReads ?_) ?_, own, space⟩
  · intro i k fit
    have arr : Span (retained ptr address (headers 4) signature key) (headers 4) 96 :=
      regionSpan _ (by decide)
    have past : DisjointRead (sp + 64) 8 (headers 4) 48 := away (by decide)
    have gap : DisjointRead (headers 4 + 48) 24 (headers 4) 48 := away (by decide)
    change i + k ≤ 48 at fit
    exact run.priorRead back (arr.field i k (by omega)) (past.field i k fit) (gap.field i k fit)
  apply own.protectedReads
  intro a n held apart
  have hp := (space.apart held).storeField 48 24 (by decide)
  exact run.priorRead back (held.mono fun x h => .inl
    (Core.StackItems.mono (fun _ hh => .inl hh) h))
    (apart _ _ (VerifySequenceFixture.kept (by decide))) hp

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
