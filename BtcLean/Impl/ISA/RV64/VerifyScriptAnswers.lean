import BtcLean.Impl.ISA.RV64.VerifyScriptPrepared
import BtcLean.Impl.ISA.RV64.VerifyScriptBadEncoding
import BtcLean.Impl.ISA.RV64.VerifyScriptSigning
import BtcLean.Impl.ISA.Spend.ScriptCodeDeleted

/-!
  # CHECKSIG in Bitcoin Core on RV64, for any legacy script code

  The linked signature helper gives the answer of the reference rule for
  every nonempty signature and key. The locking script is arbitrary, except
  that its script code must parse without an OP_CODESEPARATOR. The replies
  of the allocator, SHA-256 and the curve library are assumed as before.

  Checked claims:
  * A signature that DERSIG refuses returns failure with SIG_DER.
  * Every other call returns success and stores the ECDSA decision on the
    script code after FindAndDelete.
  * The caller reads back exactly this answer.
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
open KeyHash.Bip66 (argument rule_result)
open ScriptDelete (Steps respondDelete resultBuffer reallocEntry resultObject)
open Verify (child)
open BtcLean.Secp256k1
open BtcLean.Script (ecdsaScriptCode findAndDelete pushEncoding)
open Spend (checkSigAnswer CheckSigReturned)
open Core.Legacy (caller)
open Core.SecpParse (Faithful)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap out : Memory} {array buffer ptr address : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t u v w : State} {n : Nat}
  {method : UInt8}

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signed : BtcLean.Script}
  {spent : List TxOut}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {ctx : LoopFrame} {ok : Bool}

variable [room : StackRoom (BitVec 64)]

/-- The helper's run from its entry `t` ends with this answer. -/
def Answers (encode : Point → Vector UInt8 64) (compact : Nat → Nat → Vector UInt8 64)
    (flags : Flags) (tx : Tx) (i : Nat) (signed : BtcLean.Script) (signature key : List UInt8)
    (r : Nat → Word) (v : State) (answer : Except BtcLean.Script.ScriptError Bool) : Prop :=
  match answer with
  | .error _ => ∃ u, BadEncoding flags signature r v u
  | .ok ok => ∃ w, CheckedTrace permissions v w ∧ w.pc = coreRV64CheckECDSASignatureBase ∧
      Framed v.mem w.mem deleteScratch 336 ∧
      Decides encode compact tx i signed signature key r w ok

/-- For every script code within the interpreter's limits the linked helper
returns the answer of the reference rule. -/
theorem checkSig (call : SigCall (supplied := caller tx i coin) script signature key ptr address
      array ctx.flags t) (bits : ctx.flags = argument flags)
    (rep : Faithful encode compact) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (clean : Spend.Clean script)
    (pos : 0 < (ecdsaScriptCode .base script signature).length)
    (space : BeforeBuffer ptr address array signature key) (bound : signature.length ≤ 520)
    (keyPos : 0 < key.length) (keyBound : key.length ≤ 520)
    (even : t.regs 1 &&& ~~~1 = t.regs 1) :
    ∃ signed : BtcLean.Script, signed.code.val = ecdsaScriptCode .base script signature ∧
      ∃ buffer v, Prepared (supplied := caller tx i coin) script signature key ptr address array
        buffer t v ctx ∧
        Answers encode compact flags tx i signed signature key t.regs v
          (checkSigAnswer flags ⟨spent, i, tx⟩ .base script signature key) := by
  let _ := caller tx i coin
  obtain ⟨buffer, v, ready⟩ := prepare call bound space
    (by rw [bits]; clear * -; rcases flags with ⟨⟩; decide +revert +kernel)
  obtain ⟨_, _, _, _, _, _, _, _, cleared⟩ := ready.path
  have small := ready.memory.bound
  have tokens : Spend.Clean (ecdsaScriptCode .base script signature) := clean.scriptCode bound
  have fits : (findAndDelete script (pushEncoding signature)).length < 2 ^ 64 :=
    small.trans_lt (by decide)
  refine ⟨⟨⟨findAndDelete script (pushEncoding signature), fits⟩⟩, rfl, buffer, v, ready, ?_⟩
  have top : t.regs 2 = child sp := call.args.2.1
  have test := ready.memory.encodings (flags := flags) cleared.pc (ready.args bits) bound top even
    ready.globals
  rw [checkSigAnswer, rule_result]
  split at test
  · rename_i yes
    obtain ⟨w, atChecker⟩ := test
    rw [ite_eq_left yes]
    exact ⟨w, atChecker.path, atChecker.pc, atChecker.writes,
      atChecker.decides (signed := ⟨⟨_, fits⟩⟩) rep limits selected
        tokens.separatorFree pos
        space bound keyPos keyBound top even ready.globals⟩
  rename_i no
  rw [ite_eq_right no]
  exact test

omit room in
/-- A decision is read back as success, the stored byte and the old status. -/
theorem Decided.returned (h : Decided ok r w y u) (frame : Framed v.mem w.mem
      deleteScratch 336) :
    CheckSigReturned (.ok ok) (u.regs 10 = 1) (readLE u.mem (child sp + 202) 1 = 1)
      ((readLE v.mem 0x4000 4).truncate 32) ((readLE u.mem 0x4000 4).truncate 32) := by
  refine ⟨by simp [h.success, Except.isOk, Except.toBool], ?_, by simp⟩
  rintro bit eq
  cases eq
  refine ⟨?_, by rw [h.status, frame _ _ (away (by decide))]⟩
  rw [h.decision]
  cases ok <;> decide

omit room in
/-- A refusal is read back as failure with SIG_DER. -/
theorem BadEncoding.returned (h : BadEncoding flags signature r v u) {before : BitVec 32}
    {result : Bool} : CheckSigReturned (.error .sigDer) (u.regs 10 = 1) result before
      ((readLE u.mem 0x4000 4).truncate 32) :=
  ⟨by simp [h.failed, Except.isOk, Except.toBool], by simp, fun _ _ => h.status⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
