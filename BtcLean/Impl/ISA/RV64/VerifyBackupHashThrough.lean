import BtcLean.Impl.ISA.RV64.VerifyBackupHashReturn

/-!
  # RV64 HASH160 across all four method calls

  Each scratch memory is quantified only after its call is reached.
  The response feeds the next checked segment with no opportunity to
  replace the state or change the original entry.

  Checked claims:
  * The actual handler returns with HASH160 of the copied key.
  * Both branches keep the original selector, header and any saved payloads.
  * Any further proof can extend that same run for every service response.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

variable {x z y out : State} {one two three four : Memory}
open KeyHash (Writing Finalizing RipemdWriting RipemdFinalizing ripemdFinalized
  LoopData HashFrame Hashed)

/-- The actual linked path from the reached hash handler, for
arbitrary independent scratch on the two calls to each hash object. -/
def DigestThrough (flags : Flags) (sig hash : List UInt8) (signature key : Script.Token)
    (ptr address array fresh : Word) (t : State) (next : State → Prop) : Prop :=
  ∃ x, Writing sig hash signature.data key.data ptr address array fresh x (Eq t) ∧
    ∀ one, ∃ z, Finalizing sig hash signature.data key.data ptr address array fresh
      one x z (Eq t) ∧
      ∀ two, ∃ v w u, RipemdWriting sig hash signature.data key.data ptr address array fresh
        one two x z v w u (Eq t) ∧
        ∀ three, ∃ y, RipemdFinalizing sig hash signature.data key.data ptr address array fresh
          one two three x z v w u y (Eq t) ∧
          ∀ four, let out := ripemdFinalized four y
            DigestReturn flags signature.data key.data ptr address array fresh t out ∧
            readLE out.mem (sp + 8) 8 = registers flags 13 &&& 1 ∧
            SavedPair flags out.mem signature.data key.data ∧ next out

/-- The checked selector and backup survive the actual hash computation
for every response to the four byte-level method calls. -/
theorem HashEntry.digest (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20) :
    DigestThrough flags sig hash signature key ptr address array fresh t (fun _ => True) := by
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
  exact ⟨done, flag.trans bit, pair.after (seq.bounds signature (by simp)).2
    (seq.bounds key (by simp)).2 header store, trivial⟩

/-- A continuation that uses the returned state can extend the same
execution without changing any earlier instruction or service choice. -/
theorem DigestThrough.extend {before after : State → Prop}
    (path : DigestThrough flags sig hash signature key ptr address array fresh t before)
    (step : ∀ out, DigestReturn flags signature.data key.data ptr address array fresh t out →
      readLE out.mem (sp + 8) 8 = registers flags 13 &&& 1 →
      SavedPair flags out.mem signature.data key.data → before out → after out) :
    DigestThrough flags sig hash signature key ptr address array fresh t after := by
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
