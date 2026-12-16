import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerFinish
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # x86-64 Core and Script reject the same malformed key

  The supplied key matches its P2PKH commitment. A bad tag or
  length makes the reached ECDSA method return false before
  transaction access. The verifier then evaluates the empty
  item and reports SCRIPT_ERR_EVAL_FALSE.

  Checked claims:
  * `rejectBadShape` proves rejection on the same selected input
    for the independent Script rules and all modeled service replies.
  * `BadShapeRejects.witness` exhibits an actual verifier return
    with zero in RAX and status 2.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low)
open Eval.Checker
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}
variable {next : State} {a : Word}
variable {start signed sigEntry keyEntry result : State} {target : Word}

open BtcLean.Script (scriptCheck)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every admitted comparison and hash reply leads through the
locking interpreter RET to a verifier decision with error 2.
The final stack traversal releases the array. The earlier two
payloads have been consumed and the remaining header is null. -/
def BadShapeRejects (sig hash signature key : List UInt8) (verdict : Bool) : Prop :=
  ComparedThrough sig hash signature key fun array ptr address _ target u =>
    ∃ t, FalseEval hash signature key ptr address array target u t ∧
      ThroughStack permissions live respond coreAMD64VerifyScriptBase sp array 4 [] t
        (Decided registers live t.mem sp 0x6000 0x5000 2 verdict)

/-- With flags clear, both Script and the linked Core verification
of the same selected key-hash spend reject a matching public key
whose tag and length are inconsistent with any accepted shape. -/
theorem rejectBadShape {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {signature key : Script.Token} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    scriptCheck .none coins i tx = false ∧
      BadShapeRejects input.scriptSig.code.val hash signature.data key.data
        (scriptCheck .none coins i tx) := by
  obtain ⟨failed, path⟩ := rejectKeyEval seq pk size same bad
  have verdict := Spend.scriptCheck_failedParse ordered selected spent seq pk size (.inl failed)
  refine ⟨verdict, ?_⟩
  rw [verdict]
  apply path.extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨t, exit⟩
  exact ⟨t, exit, exit.finish size⟩

/-- The checked verifier reaches its original return address
with the false result and the observed error in the caller slot. -/
theorem BadShapeRejects.witness {sig : List UInt8}
    (h : BadShapeRejects sig hash signature key false) :
    ∃ array ptr address target u t s back out,
      FalseEval hash signature key ptr address array target u t ∧
      CheckedTrace permissions t s ∧ s.pc = coreAMD64VerifyScriptBase + 750 ∧
      StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4 [] s back ∧
      Returns permissions back (· = out) ∧
      Decided registers live t.mem sp 0x6000 0x5000 2 false out ∧
      out.pc = 0x5000 ∧ out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 := by
  obtain ⟨array, ptr, address, _, target, u, t, checked, s, back, path, entry, deleted,
    before, out, trace, dec, last, result⟩ := ComparedThrough.witness h
  exact ⟨array, ptr, address, target, u, t, s, back, out, checked, path, entry, deleted,
    ⟨before, out, trace, dec, last, rfl⟩, result, result.1, result.2.2.2.1,
    result.2.2.2.2.1 (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
