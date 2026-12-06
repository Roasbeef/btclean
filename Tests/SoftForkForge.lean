import Tests.ScriptSpend.Harness
import BtcLean.Consensus.ConnectBlock
/-!
  # Mutated real blocks under a forged header

  A transaction changed inside a real block changes its txid, so the header's
  merkle root no longer commits to the block and the block fails `stateless`;
  with the merkle root recomputed the header hash changes and fails mainnet
  proof of work. The soft-fork cases of `Tests/SoftForkBlocks.lean` that
  change a transaction therefore connect the mutated block under a forged
  header and relaxed proof-of-work parameters, and connect the same forged
  header over the unchanged transactions as the control that the forging
  alone breaks no rule.

  `forgedPow` is mainnet with minimum-difficulty blocks allowed and the limit
  raised to `2 ^ 256 - 1`. Off a retarget boundary, `getNextWorkRequired`
  then requires the limit's compact bits of a header more than twice the
  target spacing (twenty minutes) after its parent, and nearly every hash
  meets those bits. `forge` recomputes the merkle root, sets the bits to the
  limit, moves the time to at least twenty minutes and one second after the
  parent, and steps the nonce until the hash meets the bits. Every other
  header field, and so the link to the parent and the version, is the real
  one. The later time can only make a lock time that reads the block's time
  final (below CSV the cutoff is the block's time; from CSV it is the median
  time past of the previous headers, which is unchanged).

  The verdict of `connectBlockVerdict` names a rule, `scripts` for any
  script failure. `inputError` names the script error itself: the result of
  `verifyScript` on one input of the block, under the flags the block gets
  from its height and hash, by Core's name (`script_error.cpp`).

  The mutations: `paddedSignature` adds a zero byte before the `r` integer
  of the first push of a scriptSig, a DER signature: the strict (BIP66)
  encoding check rejects an `r` whose first byte is zero unless its second
  has the top bit set, and after the added byte the second is the old first,
  either zero or below `0x80` in a strict encoding. The lax parser Core
  verifies with drops leading zeros and reads the same `(r, s)`. A legacy
  signature hash does not cover any scriptSig (the scriptCode of a
  pay-to-public-key-hash spend does not contain the signature, so
  `FindAndDelete` removes nothing), so the signature still verifies without
  DERSIG. `withLockTime` and
  `withSequence` change a field the signature hash covers.
-/

namespace Tests.SoftForkForge

open BtcLean BtcLean.Consensus BtcLean.Consensus.Pow BtcLean.Serialize BtcLean.Script

/-- Mainnet proof of work with minimum-difficulty blocks allowed and the
limit raised to `2 ^ 256 - 1`. -/
def forgedPow : PowParams :=
  { PowParams.mainnet with allowMinDifficultyBlocks := true, powLimit := 2 ^ 256 - 1 }

/-- A transaction with its witness-free body changed by `f`, the witnesses
kept: a legacy body must keep an input, and a SegWit body must keep its
input count and so its witnesses in place. `none` for an empty transaction
or when `f` gives `none`. -/
def mapBody (f : TxBody → Option TxBody) : Tx → Option Tx
  | .legacy body _ => f body >>= Tx.legacy?
  | tx@(.segwit _ ins _ _ _) => do
    let body ← f tx.body
    unless body.inputs.val.length = ins.val.length do none
    let ins' := zipInputs body.inputs (segwitWitnesses ins)
    if h : ∃ input, input ∈ ins'.val ∧ input.witness.NonEmpty then
      some (.segwit body.version ins' body.outputs body.lockTime h)
    else none
  | .empty .. => none

/-- The coinbase with the commitment bytes of its last witness-commitment
output replaced by `commitment`. -/
def withWitnessCommitment (commitment : Hash256) (coinbase : Tx) : Option Tx :=
  mapBody (fun body => do
    let outputs := body.outputs.val
    let index ← (outputs.zipIdx.reverse.find? fun (o, _) => o.witnessCommitment?.isSome).map
      (·.2)
    let output ← outputs[index]?
    let code := output.scriptPubKey.code.val
    let counted ← CountedList.ofList? (code.take 6 ++ commitment.val ++ code.drop 38)
    let outputs' ← CountedList.ofList?
      (outputs.set index { output with scriptPubKey := ⟨counted⟩ })
    return { body with outputs := outputs' }) coinbase

/-- The transactions `txs` replacing the block's, with the coinbase's witness
commitment recomputed over them when the block records one (BIP141: the
double SHA-256 of the witness merkle root and the coinbase's reserved
value). -/
def recommit (block : Block) (txs : List Tx) : Option (List Tx) := do
  match block.recordedWitnessCommitment?, block.witnessReservedValue? with
  | some _, some reserved =>
    let root := Block.witnessRoot { block with txs := ← CountedList.ofList? txs }
    let coinbase ← txs.head?
    let coinbase' ← withWitnessCommitment (witnessCommitment root reserved) coinbase
    return coinbase' :: txs.drop 1
  | _, _ => return txs

/-- The block with transactions `txs`, its witness commitment recomputed by
`recommit`, under a forged header: the merkle root of their txids, the bits
of `forgedPow`'s limit, the time at least 1,201 seconds after `parent`'s,
and the first nonce from the real one, within a thousand steps, whose hash
meets those bits. `none` if `txs` is too long or no nonce in the range
does. -/
def forge (block : Block) (parent : BlockHeader) (txs : List Tx) : Option Block := do
  let txs ← recommit block txs
  let counted ← CountedList.ofList? txs
  let base : BlockHeader := { block.header with
    merkleRoot := Merkle.root (txs.map Tx.txid)
    bits := forgedPow.powLimitCompact
    time := max block.header.time (parent.time + 1201) }
  let header ← (List.range 1000).findSome? fun k =>
    let h := { base with nonce := base.nonce + k.toUInt32 }
    if forgedPow.checkProofOfWork h.hash h.bits then some h else none
  return ⟨header, counted⟩

/-- The block's transactions with the one at `index` replaced by `f` of
it; `none` if there is none there or `f` gives `none`. -/
def replaceTx (block : Block) (index : Nat) (f : Tx → Option Tx) : Option (List Tx) := do
  let tx ← block.txs.val[index]?
  let tx' ← f tx
  return block.txs.val.set index tx'

/-- A transaction with input `index` changed by `f`, its witness kept. -/
def mapInput (index : Nat) (f : TxIn → Option TxIn) : Tx → Option Tx :=
  mapBody fun body => do
    let input ← body.inputs.val[index]?
    let input' ← f input
    let inputs ← CountedList.ofList? (body.inputs.val.set index input')
    return { body with inputs }

/-- A transaction with lock time `lockTime`. -/
def withLockTime (lockTime : UInt32) : Tx → Option Tx :=
  mapBody fun body => some { body with lockTime }

/-- A transaction with input `index`'s sequence set to `sequence`. -/
def withSequence (index : Nat) (sequence : UInt32) : Tx → Option Tx :=
  mapInput index fun input => some { input with sequence }

/-- The scriptSig with its first push, a DER signature `30 L 02 lenR r 02
lenS s` and a hash-type byte, re-encoded with a zero byte before `r`: `30
(L + 1) 02 (lenR + 1) 00 r 02 lenS s`. `none` unless the first push is a
direct push of fewer than 75 bytes with that shape. -/
def paddedSignature (scriptSig : List UInt8) : Option (List UInt8) :=
  match scriptSig with
  | n :: rest =>
    let sig := rest.take n.toNat
    match sig with
    | 0x30 :: len :: 0x02 :: lenR :: body =>
      if n.toNat < 75 ∧ sig.length = n.toNat ∧ lenR.toNat < body.length then
        some ((n + 1) :: 0x30 :: (len + 1) :: 0x02 :: (lenR + 1) :: 0x00 :: body ++
          rest.drop n.toNat)
      else none
    | _ => none
  | [] => none

/-- A legacy transaction with input `index`'s signature padded by
`paddedSignature`. -/
def withPaddedSignature (index : Nat) : Tx → Option Tx :=
  mapInput index fun input => do
    let code ← paddedSignature input.scriptSig.code.val
    let counted ← CountedList.ofList? code
    return { input with scriptSig := ⟨counted⟩ }

/-- The result of `verifyScript` on input `input` of transaction `txIndex`
of the block, connected at `height` under `params`, with the coins of its
inputs read from `utxos`: `OK` or Core's name for the error. The coins must
all be in `utxos` (none created earlier in the block). -/
def inputError (params : ChainParams) (height : Nat) (block : Block) (utxos : UtxoSet)
    (txIndex input : Nat) : String :=
  match block.txs.val[txIndex]? with
  | none => "no such transaction"
  | some tx =>
    match tx.body.spends.mapM utxos.lookup, tx.body.inputs.val[input]? with
    | some coins, some txIn =>
      match coins[input]? with
      | some coin =>
        let flags := params.scriptFlags.blockScriptFlags height block.header.hash
        Tests.ScriptSpend.resultName (verifyScript flags ⟨coins.map Coin.output, input, tx⟩
          txIn.scriptSig.code.val coin.output.scriptPubKey.code.val (tx.inputWitness input))
      | none => "no such coin"
    | _, _ => "coins missing"

end Tests.SoftForkForge
