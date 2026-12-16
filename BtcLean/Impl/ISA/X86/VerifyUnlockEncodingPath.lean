import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingData

/-!
  # A matched key through both encoding returns

  With flags clear, neither routine requires a valid signature
  encoding or a particular key format. The statements stop before
  invoking the transaction checker. All previous comparison and
  hash service choices remain explicit.

  Checked claims:
  * Each admissible response chain reaches +685 with success in EAX.
  * The physical script is the independent deletion result.
  * A response witness exists for every such input pair.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached state after both calls retains the original vectors,
the actual script code and the saved checker address. -/
def CheckedEncodings (hash signature key : List UInt8) (array ptr address : Word)
    (v u result : State) : Prop :=
  let code := Script.findAndDelete (Script.payToPubKeyHashScript hash)
    (Script.pushEncoding signature)
  (∃ buffer last out first,
    BothChecks hash signature key ptr address array buffer v u last out first result) ∧
  result.pc = coreAMD64EvalCheckSigBase + 685 ∧ result.regs 0 = 1 ∧
  MainStack permissions live result.mem sp array 4 [(ptr, signature), (address, key)] ∧
  Core.Storage result.mem scriptCode scriptCode code.length ∧
  Core.ScriptRange result.mem scriptCode (scriptCode + word code.length) code ∧
  readLE result.mem helperSP 8 = 0x4800 ∧ readLE result.mem (helperSP + 44) 4 = 0 ∧
  readLE result.mem (sp + 178) 1 = 1

/-- For the two original pushes and the supplied output with a matching
key hash, every earlier admissible response reaches the two checked
encoding returns with the same stack and the computed deletion result. -/
theorem reachCheckedEncodings {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u =>
        ∃ state, CheckedEncodings hash signature.data key.data
          array ptr address target u state) := by
  apply (reachEncoding seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨data, last, s, t, done, out, first, start⟩
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  obtain ⟨state, proof⟩ := start.both size pos bound
  have script := proof.script size bound
  exact ⟨state, ⟨data, last, out, first, proof⟩, proof.state.1, proof.state.2.1,
    proof.stack, script.1, script.2, proof.inputs⟩

/-- The matching inputs admit an actual response chain through both
returns without a hypothesis on any checker object or verdict. -/
theorem existsCheckedEncodings {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u state,
      CheckedEncodings hash signature.data key.data array ptr address target u state := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ :=
    (reachCheckedEncodings seq pk size same).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
