import BtcLean.Impl.ISA.RV64.VerifyKeyHashDecisionFrame

/-!
  # Preserve both unlocking items through EQUALVERIFY

  The comparison writes into the third slot and may copy a single true
  byte into a separate allocation. The next store updates either the error
  or the stack end. Both locations lie outside the original two slots.

  Checked claims:
  * The two earlier headers and their payloads survive publication and the next store.
  * The outer header accounts for the new third item on both branches.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both unlocking items remain in the first two slots after publication
and any single store to the live set outside those slots. -/
theorem Decided.prefixWith {ctx : LoopFrame} {a : Word} {n : Nat} {value : Word}
    (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s ctx)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) (active : Span live a n)
    (awayFrom : DisjointRead a n (headers 4) 48) :
    Eval.Payload.Appended permissions ctx.reserved (storeLE n t.mem a value) array 4
      [(ptr, signature), (address, key)] := by
  have space := origin.booleanSpace sa kb
  obtain ⟨arr, _, _⟩ := origin.reuse sa kb
  subst array
  obtain ⟨_, _, _, _, _, state⟩ := pair
  obtain ⟨contents, owned, slots⟩ := state.store.contents
  refine ⟨contents.after (Core.StackItems.headersOfReads ?_)
      ((owned.restrict ctx.sub).protectedReads ?_),
    owned, slots⟩
  · intro i k fit
    change i + k ≤ 48 at fit
    have stack : DisjointRead (sp + 64) 8 (headers 4) 48 := away (by decide)
    have slot : DisjointRead (headers 4 + 48) 24 (headers 4) 48 := away (by decide)
    have temp : DisjointRead (child sp + 120) 8 (headers 4) 48 := away (by decide)
    have data : DisjointRead (payload 2) 1 (headers 4) 48 := away (by decide)
    rw [(awayFrom.field i k fit).read_store]
    exact run.read (stack.field i k fit) (slot.field i k fit) (temp.field i k fit)
      (data.field i k fit)
  intro b k held gap
  rw [(gap _ _ active).read_store]
  exact run.read (gap _ _ (kept (by decide))) ((slots.apart
    (held.mono fun _ => Core.StackItems.mono ctx.sub)).storeField 48 24 (by decide))
    (gap _ _ (kept (by decide)))
    (space.apart (held.mono fun _ h => .inl (Core.StackItems.mono (fun _ hh => .inl hh) h)))

/-- The clear-flag path keeps both original items after the status store. -/
theorem Decided.prefix {a : Word} {n : Nat} {value : Word}
    (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) (active : Span live a n)
    (awayFrom : DisjointRead a n (headers 4) 48) :
    Eval.Payload.Appended permissions live (storeLE n t.mem a value) array 4
      [(ptr, signature), (address, key)] :=
  run.prefixWith pair origin.history sa kb active awayFrom

/-- Publication advances the outer stack end by one header while
retaining its original start and capacity. -/
theorem Decided.header {ctx : LoopFrame} (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s ctx) :
    Core.Output.Header t.mem (sp + 56) (headers 4) (headers 4 + 72) (headers 4 + 96) := by
  have ⟨⟨v, ⟨⟨u, ⟨arr, _⟩, _⟩, _⟩, _⟩, _, _, _, _, _, _, mem⟩ := run
  subst array
  obtain ⟨_, _, _, _, _, state⟩ := pair
  obtain ⟨first, _, last⟩ := state.store.header
  refine ⟨?_, ?_, ?_⟩
  · exact (run.read (away (by decide)) (away (by decide)) (away (by decide))
      (away (by decide))).trans first
  · rw [mem, commitBoolean]
    exact Scan.read_eight ..
  exact (run.read (away (by decide)) (away (by decide)) (away (by decide))
    (away (by decide))).trans last

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
