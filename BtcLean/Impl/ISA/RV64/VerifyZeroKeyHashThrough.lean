import BtcLean.Impl.ISA.RV64.VerifyZeroKeyDigestInputs
import BtcLean.Impl.ISA.RV64.VerifyNullHashReturn

/-!
  # The measured HASH160 execution with an empty key

  Checked claims:
  * For every sequence of method scratch values, the result retains the selector and saved vector.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
open Eval.Payload.Initial (zeroKeyItems)
variable {s t : State}
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {signature : Script.Token}
open SequencePool (payload headers)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {u v w : State} {fresh : Word}
variable {x z y out : State} {one two three four : Memory}
open KeyHash (EmptyWriting EmptyFinalizing EmptyRipemdWriting EmptyRipemdFinalizing
  ripemdFinalized)

open KeyHash (LoopData)

/-- The base-version interpreter slots hold the measured script,
actual consensus word, caller's execution record and checker pointer. -/
theorem ZeroKeyHashEntry.control (h : ZeroKeyHashEntry flags sig hash signature s t) :
    LoopData t.mem (registers flags 13) := by
  obtain ⟨_, frame⟩ := h.exit
  obtain ⟨_, _, _, _, arg, checker, _, record, _⟩ := h.lock.call
  obtain ⟨_, script, word, data, object⟩ := h.args
  exact ⟨h.reader.2.1, h.reader.1, h.fields, frame.alt, frame.last,
    script, word.trans arg, data.trans record, object.trans checker⟩

/-- At the fourth return the digest, control words and frame all
come from the particular checked entry that began this computation. -/
theorem ZeroKeyHashEntry.returned (h : ZeroKeyHashEntry flags sig hash signature s t)
    (run : EmptyRipemdFinalizing sig hash signature.data []
      (firstPtr signature.data) 0 (headers 4) 0
      one two three x z v w u y (Eq t)) (four : Memory) :
    NullDigestReturn flags signature.data [] (firstPtr signature.data) 0 (headers 4) 0
      t (ripemdFinalized four y) := by
  have first := run.1.1.1.writing
  obtain ⟨_, rfl, loop, frame⟩ := first.origin
  exact ⟨run.hashed four, fun j hj => (run.loop four j hj).trans (loop j hj),
    fun a n gap dst => (run.outside four gap dst).trans (frame a n gap dst),
    run.keepControl four (first.controlFrom (by rintro _ rfl; exact h.control))⟩

/-- The actual linked path from the reached hash handler, for
arbitrary independent scratch on the two calls to each hash object. -/
def ZeroKeyDigestThrough (flags : Flags) (sig hash : List UInt8) (signature : Script.Token)
    (t : State) (next : State → Prop) : Prop :=
  ∃ x, EmptyWriting sig hash signature.data []
    (firstPtr signature.data) 0 (headers 4) 0 x (Eq t) ∧
    ∀ one, ∃ z, EmptyFinalizing sig hash signature.data []
      (firstPtr signature.data) 0 (headers 4) 0
      one x z (Eq t) ∧
      ∀ two, ∃ v w u, EmptyRipemdWriting sig hash signature.data []
        (firstPtr signature.data) 0 (headers 4) 0 one two x z v w u (Eq t) ∧
        ∀ three, ∃ y, EmptyRipemdFinalizing sig hash signature.data []
          (firstPtr signature.data) 0 (headers 4) 0 one two three x z v w u y (Eq t) ∧
          ∀ four, let out := ripemdFinalized four y
            NullDigestReturn flags signature.data []
              (firstPtr signature.data) 0 (headers 4) 0 t out ∧
            readLE out.mem (sp + 8) 8 = registers flags 13 &&& 1 ∧
            SavedZeroKey flags out.mem signature.data ∧ next out

/-- The checked selector and backup survive the actual hash computation
for every response to the four byte-level method calls. -/
theorem ZeroKeyHashEntry.digest (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20) :
    ZeroKeyDigestThrough flags sig hash signature t (fun _ => True) := by
  obtain ⟨x, first⟩ := h.write seq size
  refine ⟨x, first, fun one => ?_⟩
  obtain ⟨z, fin⟩ := first.finalizing one
  refine ⟨z, fin, fun two => ?_⟩
  obtain ⟨v, ctor⟩ := fin.ripemd two
  obtain ⟨w, u, writing⟩ := ctor.write
  refine ⟨v, w, u, writing, fun three => ?_⟩
  obtain ⟨y, last⟩ := writing.finalizing three
  refine ⟨y, last, fun four => ?_⟩
  have done := h.returned last four
  obtain ⟨bit, pair⟩ := h.backup seq
  obtain ⟨flag, header, store⟩ := done.preserves
  exact ⟨done, flag.trans bit,
    pair.after (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1 header store, trivial⟩

/-- A continuation that uses the returned state can extend the same
execution without changing any earlier instruction or service choice. -/
theorem ZeroKeyDigestThrough.extend {before after : State → Prop}
    (path : ZeroKeyDigestThrough flags sig hash signature t before)
    (step : ∀ out, NullDigestReturn flags signature.data []
      (firstPtr signature.data) 0 (headers 4) 0 t out →
      readLE out.mem (sp + 8) 8 = registers flags 13 &&& 1 →
      SavedZeroKey flags out.mem signature.data → before out → after out) :
    ZeroKeyDigestThrough flags sig hash signature t after := by
  obtain ⟨x, first, rest⟩ := path
  refine ⟨x, first, fun one => ?_⟩
  obtain ⟨z, fin, next⟩ := rest one
  refine ⟨z, fin, fun two => ?_⟩
  obtain ⟨v, w, u, writing, tail⟩ := next two
  refine ⟨v, w, u, writing, fun three => ?_⟩
  obtain ⟨y, last, returned⟩ := tail three
  refine ⟨y, last, fun four => ?_⟩
  obtain ⟨done, flag, pair, prior⟩ := returned four
  exact ⟨done, flag, pair, step _ done flag pair prior⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
