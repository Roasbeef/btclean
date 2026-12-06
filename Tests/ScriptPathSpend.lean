import BtcLean.Script.Spend.ScriptPathSpend
/-!
  # A Taproot script-path spend through `scriptCheck`

  Concrete instances of `scriptCheck_singleKeyTapscript`
  (`BtcLean/Script/Spend/ScriptPathSpend.lean`). Each case builds a
  two-leaf Taproot tree whose leaves are the single-key tapscripts
  `<pkA> OP_CHECKSIG` and `<pkB> OP_CHECKSIG`, computes the output key `q`
  for an internal secret key and the tree's root, and builds a one-input
  SegWit transaction spending `OP_1 <q>` by one of the two leaves. The input
  is signed with that leaf's key over the BIP342 tapscript signature hash,
  and the witness is `[signature, leaf script, control block]`, the control
  block holding the sibling leaf's hash as its one-element merkle path.

  For each case the file checks two things on the finished transaction:
  that every hypothesis of `scriptCheck_singleKeyTapscript` holds, read
  against the control block actually in the witness (so the hypotheses are
  satisfiable), and the verdict `scriptCheck` returns under every consensus
  flag. A signature with one bit flipped, a control block with the wrong
  parity bit, a wrong sibling hash, and a wrong leaf version each fail.

  The second half does the same for `scriptCheck_thresholdTapscript`, with
  a tree whose leaves are `<pkA> OP_CHECKSIG` and the threshold tapscript
  over three keys: every pair of signers passes a 2-of-3 threshold, three
  signers pass 3-of-3 and one signer passes 1-of-3; one signer too few or
  too many, a flipped signature bit, and each wrong control block fail.

  Each `#guard` runs at build time.
-/

namespace Tests.ScriptPathSpend

open BtcLean BtcLean.Script BtcLean.Serialize BtcLean.Secp256k1 BtcLean.Secp256k1.Point

set_option linter.hashCommand false

/-- How a test case changes the honest witness. -/
inductive Mutation where
  /-- The honest witness. -/
  | none
  /-- The last byte of the signature with its low bit flipped. -/
  | flipBit
  /-- The control block's parity bit inverted. -/
  | wrongParity
  /-- The control block's merkle path holding a wrong sibling hash. -/
  | wrongSibling
  /-- The control block's leaf version `0xc2` in place of `0xc0`. -/
  | wrongLeafVersion
  deriving DecidableEq

/-- Which leaf of the two-leaf tree the input spends. -/
inductive Leaf where
  /-- The leaf `<pkA> OP_CHECKSIG`. -/
  | a
  /-- The leaf `<pkB> OP_CHECKSIG`. -/
  | b
  deriving DecidableEq

/-- The one-input transaction spending the two-leaf output of the internal
secret key `internal` and the leaf keys `dA` and `dB` through `leaf`, signed
with that leaf's key and the nonce `k` for the hash type `hashType` (`none`
for the 64-byte SIGHASH_DEFAULT form) and changed as `mutation` says.
Returns whether the hypotheses of `scriptCheck_singleKeyTapscript` hold for
it, and the `scriptCheck` verdict under every consensus flag. -/
def spend (internal dA dB k : Nat) (leaf : Leaf) (hashType : Option UInt8)
    (mutation : Mutation) : Option (Bool × Bool) := do
  let scriptA := singleKeyTapscript (serializeXOnly (smul dA generator))
  let scriptB := singleKeyTapscript (serializeXOnly (smul dB generator))
  let (d, script, sibling) := match leaf with
    | .a => (dA, scriptA, scriptB)
    | .b => (dB, scriptB, scriptA)
  let path := [Taproot.tapLeafHash tapscriptLeafVersion sibling]
  let root := Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path
  let internalKey := serializeXOnly (smul internal generator)
  let (odd, q) ← Taproot.tweakPubKey internalKey root
  let scriptPubKey ← CountedList.ofList? (0x51 :: 0x20 :: q)
  let coin : Coin := ⟨⟨100000, ⟨scriptPubKey⟩⟩, ⟨800000, false⟩⟩
  let payout ← CountedList.ofList? ([0x00, 0x14] ++ List.replicate 20 0x22)
  let input : TxIn := ⟨⟨0, 0⟩, ⟨⟨[], by decide⟩⟩, 0xffffffff⟩
  let inputs ← CountedList.ofList? [input]
  let outputs ← CountedList.ofList? [(⟨90000, ⟨payout⟩⟩ : TxOut)]
  let unsigned ← Tx.legacy? ⟨2, inputs, outputs, 0⟩
  let ht := hashType.getD 0
  let ext : Sighash.ScriptPathExtension :=
    { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
      codeSeparatorPosition := 0xFFFFFFFF }
  let sighash ← Sighash.taproot [coin.output] unsigned 0 ht none (some ext)
  let sig ← Schnorr.signWithNonce d k sighash.bytes
  let sig := if mutation = .flipBit then sig.dropLast ++ [sig.getLast! ^^^ 1] else sig
  let element := match hashType with
    | none => sig
    | some h => sig ++ [h]
  let blockOdd := if mutation = .wrongParity then !odd else odd
  let blockPath := if mutation = .wrongSibling then [List.replicate 32 0x5a] else path
  let blockVersion : UInt8 :=
    if mutation = .wrongLeafVersion then 0xc2 else tapscriptLeafVersion
  let control := Taproot.ControlBlock.build blockVersion blockOdd internalKey blockPath
  let elementBytes ← CountedList.ofList? element
  let scriptBytes ← CountedList.ofList? script
  let controlBytes ← CountedList.ofList? control
  let stack ← CountedList.ofList? [elementBytes, scriptBytes, controlBytes]
  let segwitInputs ← CountedList.ofList? [SegwitInput.mk input stack]
  if hw : ∃ i, i ∈ segwitInputs.val ∧ i.witness.NonEmpty then
    let tx := Tx.segwit 2 segwitInputs outputs 0 hw
    let coins := [coin]
    let hypotheses :=
      script == singleKeyTapscript (serializeXOnly (smul d generator)) &&
      decide (0 < internal) && decide (internal < groupOrder) &&
      blockPath.all (·.length == 32) &&
      decide (blockPath.length ≤ Taproot.ControlBlock.maxPathLength) &&
      Taproot.tweakPubKey internalKey
        (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) blockPath) ==
        some (blockOdd, q) &&
      coins.length == tx.body.inputs.val.length &&
      (tx.body.inputs.val[0]?.map (·.scriptSig.code.val)) == some [] &&
      (coins[0]?.map (·.output.scriptPubKey.code.val)) == some (0x51 :: 0x20 :: q) &&
      tx.inputWitness 0 == [element, script,
        Taproot.ControlBlock.build tapscriptLeafVersion blockOdd internalKey blockPath] &&
      match SpendContext.schnorrHashType element with
      | some (h, body) =>
        match Sighash.taproot (coins.map Coin.output) tx 0 h none (some ext) with
        | some digest => Schnorr.signWithNonce d k digest.bytes == some body
        | none => false
      | none => false
    pure (hypotheses, scriptCheck Flags.all coins 0 tx)
  else none

-- The consensus flag set the cases run under has WITNESS and TAPROOT on.
#guard Flags.all.witness && Flags.all.taproot

-- SIGHASH_DEFAULT, 64 bytes, through either leaf: the hypotheses hold and
-- the spend passes.
#guard spend 3 5 7 11 .a none .none == some (true, true)
#guard spend 3 5 7 11 .b none .none == some (true, true)
#guard spend (groupOrder - 1) 12345 54321 99 .a none .none == some (true, true)

-- Explicit hash types, 65 bytes: SIGHASH_ALL, SIGHASH_NONE, SIGHASH_SINGLE,
-- and SIGHASH_ALL | SIGHASH_ANYONECANPAY.
#guard spend 3 5 7 11 .a (some 0x01) .none == some (true, true)
#guard spend 3 5 7 11 .b (some 0x02) .none == some (true, true)
#guard spend 3 5 7 11 .a (some 0x03) .none == some (true, true)
#guard spend 3 5 7 11 .b (some 0x81) .none == some (true, true)

-- A flipped bit in the signature: the hypotheses fail, and so does the spend.
#guard spend 3 5 7 11 .a none .flipBit == some (false, false)
#guard spend 3 5 7 11 .b (some 0x01) .flipBit == some (false, false)

-- The wrong parity bit in the control block: the commitment check fails.
#guard spend 3 5 7 11 .a none .wrongParity == some (false, false)
#guard spend 3 5 7 11 .b none .wrongParity == some (false, false)

-- A wrong sibling hash in the merkle path: the recomputed root differs, so
-- the commitment check fails.
#guard spend 3 5 7 11 .a none .wrongSibling == some (false, false)
#guard spend 3 5 7 11 .b (some 0x01) .wrongSibling == some (false, false)

-- A wrong leaf version: the leaf hash differs, so the commitment check fails.
#guard spend 3 5 7 11 .a none .wrongLeafVersion == some (false, false)
#guard spend 3 5 7 11 .b none .wrongLeafVersion == some (false, false)

/-! ## The 2-of-3 threshold leaf -/

/-- The secret keys of the threshold leaf's three keys, in script order. -/
def thresholdKeys : List Nat := [21, 22, 23]

/-- The nonces the three keys sign with, in script order. -/
def thresholdNonces : List Nat := [31, 32, 33]

/-- The one-input transaction spending, through the threshold leaf
`<pk_1> OP_CHECKSIG <pk_2> OP_CHECKSIGADD <pk_3> OP_CHECKSIGADD <k>
OP_NUMEQUAL` of a two-leaf tree (the other leaf being `<pkA> OP_CHECKSIG`),
the output of the internal secret key `internal`. Key `j` signs when
`signers[j]` is true, for the hash type `hashType`; the others leave an
empty element. With `flipFirst`, the first signature present has its last
bit flipped; `mutation` changes the control block as in `spend`. Returns
whether the hypotheses of `scriptCheck_thresholdTapscript` hold for it, and
the `scriptCheck` verdict under every consensus flag. -/
def spendThreshold (internal dA : Nat) (threshold : Nat) (signers : List Bool)
    (hashType : Option UInt8) (flipFirst : Bool) (mutation : Mutation) :
    Option (Bool × Bool) := do
  let keys := thresholdKeys.map fun d => serializeXOnly (smul d generator)
  let firstKey ← keys.head?
  let script := thresholdTapscript firstKey keys.tail threshold
  let sibling := singleKeyTapscript (serializeXOnly (smul dA generator))
  let path := [Taproot.tapLeafHash tapscriptLeafVersion sibling]
  let root := Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path
  let internalKey := serializeXOnly (smul internal generator)
  let (odd, q) ← Taproot.tweakPubKey internalKey root
  let scriptPubKey ← CountedList.ofList? (0x51 :: 0x20 :: q)
  let coin : Coin := ⟨⟨100000, ⟨scriptPubKey⟩⟩, ⟨800000, false⟩⟩
  let payout ← CountedList.ofList? ([0x00, 0x14] ++ List.replicate 20 0x22)
  let input : TxIn := ⟨⟨0, 0⟩, ⟨⟨[], by decide⟩⟩, 0xffffffff⟩
  let inputs ← CountedList.ofList? [input]
  let outputs ← CountedList.ofList? [(⟨90000, ⟨payout⟩⟩ : TxOut)]
  let unsigned ← Tx.legacy? ⟨2, inputs, outputs, 0⟩
  let ht := hashType.getD 0
  let ext : Sighash.ScriptPathExtension :=
    { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
      codeSeparatorPosition := 0xFFFFFFFF }
  let sighash ← Sighash.taproot [coin.output] unsigned 0 ht none (some ext)
  let signed ← ((thresholdKeys.zip thresholdNonces).zip signers).mapM fun ((d, k), signs) =>
    if signs then
      (Schnorr.signWithNonce d k sighash.bytes).map fun sig =>
        match hashType with
        | none => sig
        | some h => sig ++ [h]
    else some []
  let firstSigned := signed.findIdx (· ≠ [])
  let signed := if flipFirst then
      signed.modify firstSigned fun sig => sig.dropLast ++ [sig.getLast! ^^^ 1]
    else signed
  let pairs := keys.zip signed
  let firstPair ← pairs.head?
  let blockOdd := if mutation = .wrongParity then !odd else odd
  let blockPath := if mutation = .wrongSibling then [List.replicate 32 0x5a] else path
  let blockVersion : UInt8 :=
    if mutation = .wrongLeafVersion then 0xc2 else tapscriptLeafVersion
  let control := Taproot.ControlBlock.build blockVersion blockOdd internalKey blockPath
  let elements := signed.reverse ++ [script, control]
  let stack ← elements.mapM CountedList.ofList?
  let stack ← CountedList.ofList? stack
  let segwitInputs ← CountedList.ofList? [SegwitInput.mk input stack]
  if hw : ∃ i, i ∈ segwitInputs.val ∧ i.witness.NonEmpty then
    let tx := Tx.segwit 2 segwitInputs outputs 0 hw
    let coins := [coin]
    -- Each non-empty element must be a signature of its key's secret over
    -- the input's tapscript signature hash, as `hsigned` states; the test
    -- knows the secret and nonce of each key.
    let isSigned (p : (List UInt8 × List UInt8) × Nat × Nat) : Bool :=
      let ((pubkey, element), d, k) := p
      element.isEmpty ||
        (pubkey == serializeXOnly (smul d generator) &&
          match SpendContext.schnorrHashType element with
          | some (h, body) =>
            match Sighash.taproot (coins.map Coin.output) tx 0 h none (some ext) with
            | some digest => Schnorr.signWithNonce d k digest.bytes == some body
            | none => false
          | none => false)
    let hypotheses :=
      script == thresholdTapscript firstPair.1 (pairs.tail.map Prod.fst) threshold &&
      decide (1 ≤ threshold) && decide (threshold ≤ 16) && decide (pairs.tail.length < 999) &&
      pairs.all (·.1.length == 32) &&
      (pairs.zip (thresholdKeys.zip thresholdNonces)).all isSigned &&
      pairs.countP (fun p => !p.2.isEmpty) == threshold &&
      decide (0 < internal) && decide (internal < groupOrder) &&
      blockPath.all (·.length == 32) &&
      decide (blockPath.length ≤ Taproot.ControlBlock.maxPathLength) &&
      Taproot.tweakPubKey internalKey
        (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) blockPath) ==
        some (blockOdd, q) &&
      coins.length == tx.body.inputs.val.length &&
      (tx.body.inputs.val[0]?.map (·.scriptSig.code.val)) == some [] &&
      (coins[0]?.map (·.output.scriptPubKey.code.val)) == some (0x51 :: 0x20 :: q) &&
      tx.inputWitness 0 == (firstPair.2 :: pairs.tail.map Prod.snd).reverse ++
        [script, Taproot.ControlBlock.build tapscriptLeafVersion blockOdd internalKey blockPath]
    pure (hypotheses, scriptCheck Flags.all coins 0 tx)
  else none

-- Any two of the three keys sign, 64-byte and 65-byte forms: the hypotheses
-- hold and the spend passes.
#guard spendThreshold 3 5 2 [true, true, false] none false .none == some (true, true)
#guard spendThreshold 3 5 2 [true, false, true] none false .none == some (true, true)
#guard spendThreshold 3 5 2 [false, true, true] none false .none == some (true, true)
#guard spendThreshold 3 5 2 [false, true, true] (some 0x01) false .none == some (true, true)
#guard spendThreshold 3 5 2 [true, false, true] (some 0x83) false .none == some (true, true)

-- All three sign under a 3-of-3 threshold, and one signs under 1-of-3.
#guard spendThreshold 3 5 3 [true, true, true] none false .none == some (true, true)
#guard spendThreshold 3 5 1 [false, false, true] none false .none == some (true, true)

-- One signature short, or one too many, for a 2-of-3 threshold: the count
-- hypothesis fails, and `OP_NUMEQUAL` leaves false.
#guard spendThreshold 3 5 2 [true, false, false] none false .none == some (false, false)
#guard spendThreshold 3 5 2 [true, true, true] none false .none == some (false, false)

-- A flipped bit in a signature: a non-empty signature that fails aborts.
#guard spendThreshold 3 5 2 [true, true, false] none true .none == some (false, false)
#guard spendThreshold 3 5 2 [false, true, true] (some 0x01) true .none == some (false, false)

-- A wrong control block: parity bit, sibling hash, or leaf version.
#guard spendThreshold 3 5 2 [true, true, false] none false .wrongParity == some (false, false)
#guard spendThreshold 3 5 2 [true, true, false] none false .wrongSibling == some (false, false)
#guard spendThreshold 3 5 2 [true, true, false] none false .wrongLeafVersion ==
  some (false, false)

end Tests.ScriptPathSpend
