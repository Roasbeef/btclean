import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputPayload

/-!
  # The exact script ranges of effective outputs

  Checked claims:
  * Original output scripts fit the retained pool, even at the empty endpoint.
  * A blanked output has zero length in its measured header.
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

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The address of an original script and its entire measured length
lie within the allocated pool, allowing its endpoint for an empty script. -/
theorem outputScriptExtent (limits : TxLimits body) (j : Nat) (hj : j < body.outputs.val.length) :
    0x3200000 ≤ (TxFixture.outputScript body j).toNat ∧
      (TxFixture.outputScript body j).toNat + body.outputs.val[j].scriptPubKey.code.val.length ≤
        0x3300000 := by
  let xs := body.outputs.val.map (fun x => x.scriptPubKey.code.val)
  have width : xs.flatten.length ≤ 2 ^ 20 := by
    simpa only [xs, List.length_flatten, List.map_map, Function.comp_def] using limits.locking
  have valid : j < xs.length := by simpa only [xs, List.length_map]
  have offset : (xs.take j).flatten.length + body.outputs.val[j].scriptPubKey.code.val.length ≤
      xs.flatten.length := by
    have decomp : xs.flatten =
        (xs.take j).flatten ++ (xs[j] ++ (xs.drop (j + 1)).flatten) := by
      conv => lhs; rw [← List.take_append_drop j xs]
      rw [List.flatten_append, List.drop_eq_getElem_cons valid, List.flatten_cons]
    rw [decomp, List.length_append, List.length_append,
      show xs[j] = body.outputs.val[j].scriptPubKey.code.val by simp only [xs, List.getElem_map]]
    omega
  rw [TxFixture.outputScript, TxFixture.scriptPtr, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  change 0x3200000 ≤ (0x3200000 + (xs.take j).flatten.length % 2 ^ 64) % 2 ^ 64 ∧
    (0x3200000 + (xs.take j).flatten.length % 2 ^ 64) % 2 ^ 64 + _ ≤ _
  omega

/-- The live length equals zero on a blank row or the exact retained
length of the original script at this position. -/
theorem OutputHeld.scriptLength (held : OutputHeld baseMem tx i h sig method ptr n m) :
    let valid := (held.ctx.outputIndexed held.active).valid
    word held.item.scriptPubKey.code.val.length =
      if n < TxCopy.blankCount i method.toUInt32 then 0
      else word tx.body.outputs.val[n].scriptPubKey.code.val.length := by
  intro valid
  have row := held.ctx.outputIndexed held.active
  have original := (held.ctx.data.data.2.record n valid).2.2.1
  rw [BitVec.add_assoc, show (8 : Word) + 8 = 16 from rfl] at original
  rw [OutputHeld.item, ← row.fields.2.1, original]
  split <;> rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
