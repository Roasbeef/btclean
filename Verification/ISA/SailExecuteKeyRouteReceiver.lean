import SailExecuteKeyRoutePath

/-!
  # The selected verifier's actual receiver

  Read all four slices through x10 in the invoked method. The
  copied prefix again excludes only the final method byte.

  Checked claims:
  * The copied receiver supplies the selected transaction,
      signature, shortened signature, public key, locking script and
      actual method.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence keyHashLength)
open EngineWitness.KeyHash (SigVerifierCall)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s t u out v w y z b d r : State} {method : UInt8}

/-- The original method call reads the selected transaction through
its saved engine pointer and the four actual slice headers. -/
def ReceiverView (r : State) (body : TxBody) (i : Nat) (h : List UInt8)
    (signature key : Script.Token) (method : UInt8) : Prop :=
  let ptr := r.regs 10
  let engine := readLE r.mem (ptr + 8) 8
  readLE r.mem ptr 1 = 1 ∧ engine = EngineWitness.window 0 ∧
  Spend.TxFixture.BodyAt r.mem (engine + 8) i body ∧
  stackItem r.mem (ptr + 16) = signature.data ∧
  stackItem r.mem (ptr + 40) = signature.data.dropLast ∧
  stackItem r.mem (ptr + 64) = key.data ∧
  stackItem r.mem (ptr + 88) = Script.payToPubKeyHashScript h ∧
  (readLE r.mem (ptr + 112) 4).truncate 32 = method.toBitVec.zeroExtend 32

/-- A nil interface reaches the verifier with the actual selected
transaction and the four measured slices at the copied receiver. -/
theorem RoutePath.receiver (route : RoutePath signature d z r) (built : BuildPath t w y b d)
    (ret : ParserReturn t v w method signature key)
    (path : ParsePath tx i input h signature key a s t u out method)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20)
    (ok : z.regs 13 = 0) :
    SigVerifierCall z r ∧ ReceiverView r tx.body i h signature key method := by
  have entry := path.entry.encoding.parser
  obtain ⟨choice, _, back, _, output, _⟩ := built
  obtain ⟨call, tag, engine, full, short, _, script, value⟩ :=
    route.call.receiver route.copy output back ret.1 ok
  have body := route.call.transaction route.copy output back choice ret.1 entry
    bounds selected rfl unlock size ok
  obtain ⟨ks, ss⟩ := route.call.slices route.copy output back choice ret.1 entry ok
  have keyLimit := ks.2.2.2.2
  have sigLimit := ss.2.2.2.2
  have zero : ∀ x : Word, x + 0 = x := fun x => BitVec.add_zero x
  refine ⟨call, tag, engine.trans entry.engine, body, ?_, ?_, ?_, ?_, value⟩
  · rw [stackItem, zero]
    exact ShaReply.reads ss.1 (by omega) ss.2.2.1
  · have ptr := full.1
    rw [zero] at ptr
    rw [stackItem, short.1, short.2.1, ← ptr, ← full.2.1]
    refine ShaReply.reads ss.lastOffset.1 (by rw [List.length_dropLast]; omega) ?_
    intro j hj
    rw [List.getElem_dropLast]
    exact ss.2.2.1 _ _
  · rw [stackItem, zero]
    exact ShaReply.reads ks.1 (by omega) ks.2.2.1
  rw [stackItem, script.2.1, zero]
  exact ShaReply.reads (by rw [keyHashLength size]; rfl) (by rw [keyHashLength size]; decide)
    (route.call.program route.copy output back choice ret.1 entry size ok)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.RoutePath.receiver

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
