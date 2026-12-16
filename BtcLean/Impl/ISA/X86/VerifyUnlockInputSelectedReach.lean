import BtcLean.Impl.ISA.X86.VerifyUnlockInputSelected

/-!
  # The checked prefix at the signing script

  The number of preceding records and the selected outpoint fix
  the byte count before the selected script length.

  Checked claims:
  * The reached receiver holds the independent signing preimage
    through the selected outpoint.
  * Every earlier response allows every input scratch assignment.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open Core.Legacy (inputPrefix)
variable {sig pub : Script.Token} {b : BtcLean.Block} {coins : List Coin}

/-- R14 and the saved slot agree. The writer holds exactly the original
version and count, 41 bytes per preceding input and the selected outpoint. -/
theorem SelectedPoint.result {size : hash.length = 20} {work : Nat → Fin 4 → Memory}
    (h : SelectedPoint body i coin input hash signature size s out work) :
    out.pc = coreAMD64SignatureHashBase + 397 ∧ out.regs 14 = word i ∧
    (readLE out.mem (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
    readLE out.mem (writerContext + 96) 8 = word ((inputPrefix body 1).length + 41 * i + 36) ∧
    Core.Sha.Buffered out.mem writerContext
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1).take
        ((inputPrefix body 1).length + 41 * i + 36)) ∧
    Core.CheckerFields out.mem checker transaction i coin.output.value.toBitVec ∧
    BodyAt out.mem body := by
  have valid := h.live.source.valid
  have eq : body.inputs.val[i] = input :=
    Option.some.inj ((List.getElem?_eq_getElem valid).symm.trans h.selected)
  have len : (pointChunk (inputBytes body i hash signature size i) input).length =
      (inputPrefix body 1).length + 41 * i + 36 := by
    rw [pointChunk, List.length_append, List.length_append, inputBytes_before valid size le_rfl,
      input.prevout.txid.property, show (Codec.encode input.prevout.vout).length = 4 from rfl,
      Nat.add_assoc]
  refine ⟨h.pc, h.live.regs.2.2.1, h.live.flags.1, by rw [h.live.stream.count, len], ?_,
    h.live.source.fields⟩
  have bytes := Core.Legacy.recordPoint_take (sig := signature) valid size valid
  dsimp only at bytes
  rw [eq] at bytes
  rw [← len, pointChunk, inputBytes, bytes]
  exact h.live.stream

/-- The original selected caller reaches the script scan for every earlier
version and count reply, with fresh scratch choices at each input write. -/
theorem reachSelectedPoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1) :
    CountThrough tx i input coin hash sig pub (fun d _ out =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      ∀ work, ∃ y, SelectedPoint tx.body i coin input hash sig.data size out y work) := by
  have limits := Spend.TxLimits.of_weight weight member
  apply reachCount limits selected seq pk size same good last
  intro ptr address array v u t d ctor back call scratch s start out first second version count
  exact ⟨version.decision.agrees weight member ordered selected spent seq pk size same good,
    count.selectedPoint version limits selected size (seq.bounds sig (by simp)).2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
