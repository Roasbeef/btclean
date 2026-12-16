import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStreamWritten
import BtcLean.Impl.ISA.RV64.ExecuteSerializerInputCount

/-!
  # The SHA receiver is disjoint from the edited RV64 transaction

  Checked claims:
  * The retained digest and stack spans exclude every original output script.
  * The same live inputs, outputs, header and program survive the writer.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

/-- Each actual output byte lies within the original transaction pool. -/
theorem TableFrame.outputByte (held : TableFrame m heap) (limits : TxLimits body)
    (j : Nat) (hj : j < body.outputs.val.length)
    (k : Nat) (hk : k < body.outputs.val[j].scriptPubKey.code.val.length) :
    heap (TxFixture.outputScript body j + word k) =
      m (TxFixture.outputScript body j + word k) := by
  let xs := body.outputs.val.map (fun x => x.scriptPubKey.code.val)
  have width : xs.flatten.length ≤ 2 ^ 20 := by
    simpa only [xs, List.length_flatten, List.map_map, Function.comp_def] using limits.locking
  have valid : j < xs.length := by simpa only [xs, List.length_map]
  have offset : (xs.take j).flatten.length + k < xs.flatten.length := by
    have small : k < xs[j].length := by simpa only [xs, List.getElem_map]
    have decomp : xs.flatten =
        (xs.take j).flatten ++ (xs[j] ++ (xs.drop (j + 1)).flatten) := by
      conv => lhs; rw [← List.take_append_drop j xs]
      rw [List.flatten_append, List.drop_eq_getElem_cons valid, List.flatten_cons]
    rw [decomp, List.length_append, List.length_append]
    omega
  unfold TxFixture.outputScript TxFixture.scriptPtr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have region := transactionKept held.kept
  apply region
  right; right
  have bound := offset.trans_le width
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have low : (0x3200000 : Word).toNat = 0x3200000 := by decide
  unfold xs at bound
  omega

/-- Writer scratch and changes to the SHA record retain the edited
header, both pointer vectors and the effective program bytes. -/
theorem SerializerData.afterWriter {size : h.length = 20}
    (before : SerializerData body i method ptr
    (LegacyInputs.keyHashScript h sig size) m) (limits : TxLimits body)
    (store : ptr = (if sig = h then deletionPtr else 0x9000))
    (frame : TableFrame m heap) :
    SerializerData body i method ptr (LegacyInputs.keyHashScript h sig size) heap := by
  refine ⟨before.valid, before.regular, frame.header before.fields,
    before.data.lower frame.low (by decide), frame.program store ?_ before.program,
    fun j hj k hk => (frame.outputByte limits j hj k hk).trans (before.outputs j hj k hk)⟩
  change (keyHashCode h sig).length ≤ 25
  rw [keyHashCode_length size]
  split <;> decide

/-- Following the version prologue and SHA response, the serializer
can still read the same modified transaction from memory. -/
theorem VersionWritten.data (state : VersionWritten baseMem method tx.body.version t u)
    (body : SerializerBody baseMem tx i h sig method ptr b d)
    (call : VersionAt baseMem method tx.body.version d t)
    (limits : TxLimits tx.body) :
    SerializerData tx.body i method ptr (LegacyInputs.keyHashScript h sig body.size) u.mem := by
  have previous := call.call.frame.encoder.transaction limits body.size body.source body.data
  apply previous.afterWriter limits body.source
  intro p n stack record
  exact state.frame.driver p n stack (record.storeField 0 _ (by decide))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
