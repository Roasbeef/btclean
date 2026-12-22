import BtcLean.Impl.ISA.RV64.VerifyBackupSigCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPushReach

/-!
  # Building the signature push in the flagged RV64 call

  The measured signature length determines whether the builder uses its
  inline storage or grows the object. Both paths return to the same
  helper with the original flag word in a callee-saved register.

  Checked claims:
  * The checked builder returns with the canonical push of the entire signature.
  * The pushed bytes include the hash type and preserve the two input vectors.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]

open KeyHash (Entered BuiltPush pushObject)
open Core.SequencePool (signatureBuffer)

/-- Every caller that reaches CHECKSIG on a matching pair can run the
builder through the inline or external path with its actual operands. -/
theorem HashEntry.signaturePush
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (size : hash.length = 20)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out)
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (start : Entered hash [(ptr, signature.data), (address, key.data)] array 4 4
      (0x10000 + 25) 172 2240 z (lockingFrame flags s w)) :
    ∃ data call b last, BuiltPush hash signature.data key.data ptr address array data z call b last
      (lockingFrame flags s w) := by
  obtain ⟨call, entry, _, _, frame⟩ := h.invoke size start
  have saved := h.returnState (v := call) seq pub frame
  have bound := (seq.bounds signature (by simp)).2
  obtain ⟨b, built⟩ := entry.builderWith saved.cell saved.key size
  obtain ⟨a, inserted⟩ := built.insertWith entry saved.cell saved.key size bound
  obtain ⟨p, marked⟩ := inserted.marker entry built size
  obtain ⟨u, head⟩ := marked.header inserted size bound
  obtain ⟨v, branch⟩ := head.capacity built size bound
  by_cases short : signature.data.length ≤ 27
  · obtain ⟨last, path, pushed⟩ := branch.inlineReturn built inserted head size short
    exact ⟨pushObject, call, b, last, entry, built, ⟨a, p, u, v, inserted, marked, head, branch,
      Or.inl ⟨short, rfl, path⟩⟩, pushed⟩
  have long := Nat.lt_of_not_ge short
  have space := (h.history size done).beforeBuffer bound (seq.bounds key (by simp)).2
  obtain ⟨g, grown⟩ := branch.grown space inserted head size long bound
  obtain ⟨back, last, path⟩ := grown.write built inserted head branch size long bound
  obtain ⟨pushed, capacity⟩ := path.returned built head branch grown long bound
  exact ⟨signatureBuffer, call, b, last, entry, built, ⟨a, p, u, v, inserted, marked, head, branch,
    Or.inr ⟨long, rfl, capacity, g, back, grown, path⟩⟩, pushed⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
