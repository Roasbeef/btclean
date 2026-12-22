import BtcLean.Impl.ISA.RV64.VerifyBackupHashThrough
import BtcLean.Impl.ISA.RV64.VerifyNullHashReturn

/-!
  # The measured HASH160 execution with an empty signature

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
variable {s t : State}
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {key : Script.Token}
open SequencePool (payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {u v w : State} {fresh : Word}
variable {x z y out : State} {one two three four : Memory}
open KeyHash (VectorWriting VectorFinalizing VectorRipemdWriting VectorRipemdFinalizing
  ripemdFinalized)

/-- The actual linked path from the reached hash handler, for
arbitrary independent scratch on the two calls to each hash object. -/
def NullDigestThrough (flags : Flags) (sig hash : List UInt8) (key : Script.Token)
    (array fresh : Word) (t : State) (next : State → Prop) : Prop :=
  ∃ x, VectorWriting sig hash [] key.data 0 (payload 1) array fresh x (Eq t) ∧
    ∀ one, ∃ z, VectorFinalizing sig hash [] key.data 0 (payload 1) array fresh
      one x z (Eq t) ∧
      ∀ two, ∃ v w u, VectorRipemdWriting sig hash [] key.data 0 (payload 1) array fresh
        one two x z v w u (Eq t) ∧
        ∀ three, ∃ y, VectorRipemdFinalizing sig hash [] key.data 0 (payload 1) array fresh
          one two three x z v w u y (Eq t) ∧
          ∀ four, let out := ripemdFinalized four y
            NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out ∧
            readLE out.mem (sp + 8) 8 = registers flags 13 &&& 1 ∧
            SavedNullPair flags out.mem key.data ∧ next out

/-- The checked selector and backup survive the actual hash computation
for every response to the four byte-level method calls. -/
theorem NullHashEntry.digest (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20) :
    NullDigestThrough flags sig hash key array fresh t (fun _ => True) := by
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
  exact ⟨done, flag.trans bit, pair.after seq.bounds.2 header store, trivial⟩

/-- A continuation that uses the returned state can extend the same
execution without changing any earlier instruction or service choice. -/
theorem NullDigestThrough.extend {before after : State → Prop}
    (path : NullDigestThrough flags sig hash key array fresh t before)
    (step : ∀ out, NullDigestReturn flags [] key.data 0 (payload 1) array fresh t out →
      readLE out.mem (sp + 8) 8 = registers flags 13 &&& 1 →
      SavedNullPair flags out.mem key.data → before out → after out) :
    NullDigestThrough flags sig hash key array fresh t after := by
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
