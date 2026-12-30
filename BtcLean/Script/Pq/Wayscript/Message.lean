import BtcLean.Script.Pq.MerkleProof
import BtcLean.Script.Spend.VerifyScript

/-!
  # Wayscript signature messages

  The transaction supplies every witness, including the current one. An
  annex belongs to an input only if its spent output is native P2MR.

  Checked claims:
  * `message_default` excludes the old implicit hash type.
-/

namespace BtcLean.Script.Pq.Wayscript

open BtcLean.Serialize

/-- A native Waystone output is OP_2 followed by a direct 32-byte push. -/
def program? (output : TxOut) : Option (List UInt8) :=
  match witnessProgram? output.scriptPubKey.code.val with
  | some (2, root) => if root.length = 32 then some root else none
  | _ => none

/-- The signed path includes the leaf hash and every sibling in proof order. -/
def leafPathHash (script : List UInt8) (proof : MerkleProof) : List UInt8 :=
  Secp256k1.taggedHash "TapLeafPath"
    (Taproot.tapLeafHash proof.leafVersion script ++ proof.path.flatten)

/-- The transaction-wide annex hash includes one length prefix per input. -/
def shaAnnexes (ctx : SpendContext) : List UInt8 :=
  let witnesses := match ctx.tx with
    | .segwit _ inputs _ _ _ => inputs.val.map fun i => i.witness.val.map Subtype.val
    | _ => List.replicate ctx.spentOutputs.length []
  Sha256.sha256 ((ctx.spentOutputs.zip witnesses).flatMap fun (out, witness) =>
    let annex := if (program? out).isSome then Taproot.annex? witness else none
    Sighash.serializeScriptCode (annex.getD []))

open Sighash.Taproot in
/-- Compute the epoch-one TapSighash message for a Waystone input. The key
includes its type byte and has no length prefix. -/
def message (ctx : SpendContext) (pathHash key : List UInt8) (ht : UInt8)
    (pos : UInt32) : Option (List UInt8) := do
  let body := ctx.tx.body
  guard (ht != 0)
  guard (MessageDefined body ctx.spentOutputs ctx.index ht)
  let inputs := Sighash.inputCommitments body
  let input ← inputs[ctx.index]?
  let spent ← ctx.spentOutputs[ctx.index]?
  guard (program? spent).isSome
  let annex := Taproot.annex? (ctx.tx.inputWitness ctx.index)
  let shared := if anyoneCanPay ht then [] else
    shaPrevouts inputs ++ shaAmounts ctx.spentOutputs ++ shaScriptPubKeys ctx.spentOutputs ++
    shaSequences inputs ++ shaAnnexes ctx
  let outputs := if isNone ht || isSingle ht then [] else shaOutputs body.outputs.val
  let current := if anyoneCanPay ht then
      Codec.encode input.1 ++ Codec.encode spent.value ++ Codec.encode spent.scriptPubKey ++
      Codec.encode input.2 ++ (annex.map shaAnnex).getD []
    else Codec.encode (UInt32.ofNat ctx.index)
  let single := if isSingle ht then shaSingleOutput body.outputs.val ctx.index else []
  return Secp256k1.taggedHash "TapSighash"
    ([1, ht] ++ Codec.encode body.version ++ Codec.encode body.lockTime ++ shared ++
     outputs ++ [if annex.isSome then 3 else 2] ++ current ++ single ++
     pathHash ++ key ++ Codec.encode pos)

/-- SIGHASH_DEFAULT never has a Wayscript message. -/
theorem message_default (ctx : SpendContext) (pathHash key : List UInt8) (pos : UInt32) :
    message ctx pathHash key 0 pos = none := by
  rfl

end BtcLean.Script.Pq.Wayscript
