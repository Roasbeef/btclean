import BtcLean.Impl.ISA.RV64.VerifyScriptDecided
import BtcLean.Impl.ISA.RV64.VerifyScriptDigested
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubRelease
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxVerified
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxMalformed

/-!
  # Signature verification for any script code

  After the hash the checker parses the key and the signature, verifies
  them and releases its copy. The helper then returns the decision.

  Checked claims:
  * The checker's return gives the helper its answer with all inputs intact.
  * Every reply of the two parsers and the verifier leads to the caller with
    the decision of the independent ECDSA rule on this digest.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open Core.SequencePool (signatureBuffer)
open VerifySequencePool (permissions respond move)
open VerifySequenceFixture (access executable imageIndex kept)
open VerifyWitness (away sp allocate)
open Tokenizer (word)
open Scan (Framed)
open KeyHash
open KeyHash.Bip66 (argument)
open ScriptDelete (Steps respondDelete resultBuffer reallocEntry resultObject)
open Verify (child)
open BtcLean.Secp256k1
open Core.SecpParse

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap out : Memory} {array buffer ptr address : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t u v w : State} {n : Nat}
  {method : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- The checker releases its signature copy and returns the verifier's answer. -/
theorem Digested.release (h : Digested script code signature key buffer ptr address array r
    digest s x) (args : CheckerArgs flags 0 array s.regs) (parse : AtPubParse key x v w)
    (bound : signature.length ≤ 520)
    (pc : y.pc = coreRV64CheckECDSASignatureBase + 342)
    (restore : GetOp.Restored v.regs y.regs) (writes : PubWrites x.mem y.mem)
    (value : y.regs 10 = if result then 1 else 0) :
    ∃ t, CheckerRelease signature.length s.regs y t ∧
      Answered flags script code signature key buffer ptr address array r result s t := by
  obtain ⟨link, _, _, _, _, _, one, live⟩ := args
  obtain ⟨t, release⟩ := parse.release h.after h.memory.inputs.size
    h.memory.inputs.store.signed bound live.1 (by rw [link]; decide) pc restore writes
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, loc, keep, bit, mem⟩ :=
    release
  have frame : Framed x.mem y.mem 0x7000 1168 := writes
  have inputs := h.memory.inputs.after frame (.inr (by decide))
  have s8 : t.regs 24 = s.regs 24 := keep.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨t, release, loc.trans link, bit.trans value, live.restored keep, s8.trans one,
    .of_restored keep, mem.symm ▸ inputs, mem.symm ▸
      h.confined.trans fun p k low _ => frame p k (low.storeField 0 1168 (by decide))⟩

omit supplied room in
/-- The release is a checked run, one answered request and a checked return. -/
theorem releaseSteps (h : CheckerRelease n q y t) : Steps y t := by
  obtain ⟨call, back, path, _, _, _, _, _, _, _, _, _, _, _, _, _, reply, _, _, ret, _⟩ := h
  exact ((Steps.checked path).trans (.reply (respond_kept reply))).append (returned ret)

/-- Every reply sequence of the parsers and the verifier leads to a return
with this decision. The first case has no verification call. -/
def VerifyReplies (encode : Point → Vector UInt8 64) (compact : Nat → Nat → Vector UInt8 64)
    (signature key : List UInt8) (x : State) (ok : Bool) (next : State → Prop) : Prop :=
  (ok = false ∧ RejectsParse encode signature key x ∧
    ∀ v w y, ParseRejection encode signature key x v w y → next y) ∨
  (Spend.keyParses key = true ∧ ∃ left right pad skip v w,
    LaxFields signature.dropLast left right pad skip ∧
    Lax.Verified encode compact signature key left right pad skip x v w ok ∧
    ∀ n y, Lax.Returned encode compact signature key left right pad skip x v w n y ok → next y)

omit supplied room in
/-- At least one reply sequence exists, so the statement is not empty. -/
theorem VerifyReplies.witness (h : VerifyReplies encode compact signature key x ok P)
    (bound : key.length ≤ 65) : ∃ y, P y := by
  rcases h with ⟨_, rejects, after⟩ | ⟨_, _, _, _, _, v, w, _, verified, after⟩
  · obtain ⟨v, w, y, run⟩ := rejects.witness bound
    exact ⟨y, after v w y run⟩
  obtain ⟨n, y, run⟩ := verified.witness
  exact ⟨y, after n y run⟩

/-- The decision on the key, the signature body and this digest reaches the caller. -/
theorem Digested.replies (h : Digested script code signature key buffer ptr address array r
    digest s x) (rep : Faithful encode compact) (args : CheckerArgs flags 0 array s.regs)
    (bound : signature.length ≤ 520) (shape : Spend.HasKeyShape key) (top : r 2 = child sp)
    (even : r 1 &&& ~~~1 = r 1) (fixed : GlobalRegs r s.regs) :
    let ok := Ecdsa.verifyEncoded false key signature.dropLast digest.bytes
    VerifyReplies encode compact signature key x ok fun y => ∃ t, Decided ok r s y t := by
  intro ok
  have keyBound : key.length ≤ 65 := by have := keyCopyLength shape; omega
  have size := h.memory.inputs.size
  have fit : signature.dropLast.length < 2 ^ 64 := by rw [List.length_dropLast]; omega
  have test : returnedTest x = ok := by
    have start := h.after
    rw [returnedTest, Core.Legacy.Readback.resultTest, start.locals.2.2.2.2,
      Core.Legacy.Readback.readLocalKey shape start.key.contents,
      Core.Legacy.Readback.readItem start.shorter fit, start.bytes]
  have finish {v w y : State} {bit : Bool} (parse : AtPubParse key x v w)
      (pc : y.pc = coreRV64CheckECDSASignatureBase + 342)
      (restore : GetOp.Restored v.regs y.regs) (writes : PubWrites x.mem y.mem)
      (value : y.regs 10 = if bit then 1 else 0) : ∃ t, Decided bit r s y t := by
    obtain ⟨a, release, answer⟩ := h.release args parse bound pc restore writes value
    obtain ⟨t, done⟩ := answer.finish top even fixed
    obtain ⟨u, steps, ret⟩ := done.path
    exact ⟨t, ⟨u, (releaseSteps release).trans steps, ret⟩, done.pc, done.restored,
      done.success, done.decision, done.writes⟩
  by_cases bad : Spend.keyParses key = false ∨ Der.parseLax signature.dropLast = none
  · have no : ok = false := Spend.verifyEncoded_of_failed_parse
      (bad.imp_right fun h => by simp [Spend.signatureParses, h])
    refine .inl ⟨no, Lax.rejectParse h.after encode size shape bound bad, ?_⟩
    intro v w y run
    have back := run.2.2.1
    rw [no]
    exact finish run.1 back.pc back.restored back.frame back.result
  have parsed : Spend.keyParses key = true := Bool.eq_true_of_not_eq_false fun no => bad (.inl no)
  cases value : Der.parseLax signature.dropLast with
  | none => exact (bad (.inr value)).elim
  | some pair =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨ls, rs, p, q, fields⟩ := Core.SecpParse.laxFields_of_parse value
    obtain ⟨v, w, verified⟩ := Lax.verify h.after rep size shape bound parsed fields
    rw [test] at verified
    refine .inr ⟨parsed, ls, rs, p, q, v, w, fields, verified, ?_⟩
    intro n y actual
    have back := actual.1
    exact finish verified.1.1 back.pc back.restored back.frame back.result

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
