import BtcLean.Impl.ISA.X86.VerifyUnlockSigKept
import BtcLean.Impl.ISA.X86.VerifyUnlockSigByte

/-!
  # Reaching the first signature marker in the builder

  Matching key-hash spends still admit arbitrary earlier hash and
  comparison replies. For each run, the nested call returns with
  exactly the independently encoded marker. Later length bytes and
  the payload have yet to be appended.

  Checked claims:
  * The first direct or prefixed marker has been inserted.
  * The return keeps the matching input pair and locking script.
  * Every matching pair has such a concrete linked path.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- An actual insertion from a matching key-hash call through the
first return to the CScript signature builder. -/
structure SignatureMarker (hash signature key : List UInt8) (array ptr address : Word)
    (v u entry s t z out : State) : Prop where
  /-- The same caller path selected and measured these two input vectors. -/
  start : SignatureInsert hash signature key array ptr address v u entry s t z
  /-- A checked insertion and zero-length transfer returned to the original caller. -/
  returned : InsertReturn signature.length z out
  /-- The linked signature builder remains mapped. -/
  image : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript out.mem
  /-- The builder retains the output and input objects in RBX and RBP. -/
  args : out.regs 3 = helperSP + 80 ∧ out.regs 5 = array
  /-- The direct output contains a single byte. -/
  storage : Core.Storage out.mem (helperSP + 80) (helperSP + 80) 1
  /-- The inserted byte starts the independent push of the whole signature. -/
  marker : ∃ op extra, Core.ScriptRange out.mem (helperSP + 80) (helperSP + 81) [op] ∧
    Spend.signatureHeader signature = op :: extra ∧
    Script.pushEncoding signature = op :: (extra ++ signature) ∧
    Script.Token.read op (extra ++ signature) = some (⟨op, signature⟩, [])
  /-- The preceding inline scriptCode still holds all 25 original bytes. -/
  locking : Core.Storage out.mem (helperSP + 48) (helperSP + 48) 25 ∧
    Core.ScriptRange out.mem (helperSP + 48) (helperSP + 73)
      (Script.payToPubKeyHashScript hash)
  /-- The original caller, script and linked text remain live. -/
  source : Source hash out.mem
  /-- The verifier and interpreter frame reads are unchanged. -/
  caller : Caller out.mem
  /-- Both original payloads and their vector headers survive. -/
  stack : MainStack permissions live out.mem sp array 4 [(ptr, signature), (address, key)]

/-- The marker insertion returns to the selected link with its one
byte, the original operands and the inline locking program. -/
theorem SignatureInsert.complete
    (h : SignatureInsert hash signature key array ptr address v u entry s t z)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ out, SignatureMarker hash signature key array ptr address v u entry s t z out := by
  obtain ⟨out, ret⟩ := h.resume size
  obtain ⟨src, frames, stack⟩ := h.live ret
  obtain ⟨storage, marker⟩ := h.one ret bound
  exact ⟨out, h, ret, src.builderCode size,
    ⟨(ret.kept 3 (by decide)).trans (h.called.retained.1.trans h.start.path.args.1),
      (ret.kept 5 (by decide)).trans (h.called.retained.2.trans h.start.arg)⟩,
    storage, marker, h.locking ret size, src, frames, stack⟩

/-- For every preceding service choice the same matched input reaches
the return from the first nested insertion. -/
theorem reachSignatureMarker {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry s t z out,
        SignatureMarker hash signature.data key.data array ptr address target u
          entry s t z out) := by
  apply (reachSignatureInsert seq pk size same).extend
  intro array ptr address fresh call result target invoked out u site released
  rintro ⟨entry, s, t, z, h⟩
  exact ⟨entry, s, t, z, h.complete size (seq.bounds signature (by simp)).2⟩

/-- Each matching key-hash instance admits a concrete return with the
signature marker, without an assumed client result. -/
theorem existsSignatureMarker {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u entry s t z out,
      SignatureMarker hash signature.data key.data array ptr address target u entry s t z out := by
  obtain ⟨array, ptr, address, _, target, u, call⟩ :=
    (reachSignatureMarker seq pk size same).witness
  exact ⟨array, ptr, address, target, u, call⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
