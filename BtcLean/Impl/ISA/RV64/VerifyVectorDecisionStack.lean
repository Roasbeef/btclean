import BtcLean.Impl.ISA.RV64.VerifyKeyHashDecisionStack
import BtcLean.Impl.ISA.RV64.VerifyVectorEqualPairStack
import BtcLean.Impl.ISA.RV64.VerifyVectorBooleanReady

/-!
  # The active prefix after writing the comparison bit

  Checked claims:
  * Writing the status leaves the null header, key bytes and full array live.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open VerifySequenceFixture (kept live)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {v u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s a b out : State}
open Core.SequencePool (headers payload)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both unlocking items remain in the first two slots after publication
and any single store to the live set outside those slots. -/
theorem Decided.vectorPrefixWith {ctx : LoopFrame} {a : Word} {n : Nat} {value : Word}
    (run : Decided hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) (active : Span live a n)
    (awayFrom : DisjointRead a n (headers 4) 48) :
    Eval.Payload.Initial.Entries permissions ctx.reserved (storeLE n t.mem a value) array 4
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

/-- Publication advances the outer stack end by one header while
retaining its original start and capacity. -/
theorem Decided.vectorHeader {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx) :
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
