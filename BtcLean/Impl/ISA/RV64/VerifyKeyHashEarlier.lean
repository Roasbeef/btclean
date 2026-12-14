import BtcLean.Impl.ISA.RV64.VerifyKeyHashRelease

/-!
  # Retaining the two original unlocking items

  Only the stack end and the third vector header are overwritten.
  The allocation proof keeps both payloads separate from those stores.

  Checked claims:
  * The first two slots still hold the original signature and public key.
  * Both payloads and their array retain their ownership and permissions.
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
open Core.StackItems (Owned withItems withRegion restrictFresh Contents)

/-- A completed response returns exactly the memory after the
two end stores. -/
theorem Released.effect (run : Released u t) :
    t.pc = coreRV64EvalScriptBase + 460 ∧ LoopRegs u.regs t.regs ∧ t.mem = published u.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rest⟩ := run
  exact rest

/-- The two end stores preserve reads outside the two headers. -/
theorem Released.read {a : Word} {n : Nat} (run : Released u t)
    (stack : DisjointRead (sp + 64) 8 a n)
    (slot : DisjointRead (headers 4 + 48) 24 a n) :
    readLE t.mem a n = readLE u.mem a n := by
  rw [run.effect.2.2, published]
  erw [stack.read_store, (slot.storeField 8 8 (by decide)).read_store]

/-- The original data and headers remain live while Core replaces
the key copy with the digest. -/
theorem Copied.priorRead {a : Word} {n : Nat}
    (run : Copied ptr address array fresh signature key out u) (back : Released u t)
    (held : Span (retained ptr address array signature key) a n)
    (stack : DisjointRead (sp + 64) 8 a n)
    (slot : DisjointRead (headers 4 + 48) 24 a n) :
    readLE t.mem a n = readLE out.mem a n :=
  (back.read stack slot).trans (run.read held stack slot)

private theorem priorItems {items : Core.StackItems.Items} {a : Word} {data : List UInt8}
    {x : Word} (h : withItems live items x) :
    withItems live (items ++ [(a, data)]) x := by
  rw [Core.StackItems.withItems_append]
  exact .inl h

private theorem earlierOwned {items : Core.StackItems.Items} {a : Word} {data : List UInt8}
    (own : Owned live permissions.readable permissions.writable (items ++ [(a, data)])) :
    Owned live permissions.readable permissions.writable items := by
  induction items with
  | nil => exact .nil
  | cons pair rest ih =>
    obtain ⟨p, bs⟩ := pair
    exact ⟨own.head.1, restrictFresh own.head.2 (fun _ => priorItems), ih own.tail⟩

/-- The first two allocations and their slots survive both the
deallocation of the copied key and the replacement stores. -/
theorem Copied.earlier (run : Copied ptr address array fresh signature key out u)
    (back : Released u t) (done : Hashed signature key ptr address array fresh out) :
    Eval.Payload.Appended permissions live t.mem array 4 [(ptr, signature), (address, key)] := by
  obtain ⟨rfl, _, _⟩ := run.kept
  obtain ⟨_, _, _, _, _, _, _, _, stack⟩ := done
  let items := [(ptr, signature), (address, key)]
  obtain ⟨all, owned, slots⟩ := stack.contents
  have own := earlierOwned (items := items) (a := fresh) (data := key) owned
  have space := restrictFresh slots (more := withItems live items)
    (fun _ h => priorItems (a := fresh) (data := key) h)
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
