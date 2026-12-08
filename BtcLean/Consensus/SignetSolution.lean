import BtcLean.Consensus.ChainParams
import BtcLean.Consensus.Rule
import BtcLean.Block.WitnessCommitment
import BtcLean.Impl.BitcoinCore.Merkle
import BtcLean.Script.Interpreter.FindAndDelete
import BtcLean.Script.Spend.ScriptCheck
/-!
  # The signet block solution

  On a signet, Bitcoin Core v28.0's `CheckBlock` rejects a block with
  `bad-signet-blksig` unless `CheckSignetBlockSolution` accepts it
  (`src/validation.cpp:4011-4014`, `src/signet.cpp:68-151`, BIP325). This
  module transcribes that check.

  * The genesis block passes (`block.GetHash() == hashGenesisBlock`).
  * The coinbase must have a witness commitment output: the last output
    whose scriptPubKey is at least 38 bytes and opens with
    `6a 24 aa21a9ed` (`GetWitnessCommitmentIndex`,
    `src/consensus/validation.h:164-182`), which is the last output for
    which `TxOut.witnessCommitment?` succeeds (`Tx.witnessCommitmentIndex?`).
    A block without one fails.
  * `FetchAndClearCommitmentSection` (`signet.cpp:28-55`) tokenizes that
    scriptPubKey with `GetOp` (`Token.read`) and writes each token back, a
    nonempty push as `CScript() << data` (`pushEncoding`, which re-encodes
    a push minimally) and any other token as its opcode byte alone, so an
    empty `OP_PUSHDATA1` push loses its length byte. The first push longer
    than four bytes that opens with `SIGNET_HEADER`, `ecc7daa2`, gives the
    solution, the bytes after the header, and is written back as the
    header alone. Tokenizing stops at the first token that does not read,
    and the bytes from there on are dropped. The rewritten script replaces
    the original only when the header was found (`clearSignetSection`).
  * The solution is a CompactSize-prefixed scriptSig followed by a witness
    stack, with nothing after it (`signet.cpp:96-103`); a solution that does
    not parse fails. Without a solution the scriptSig and witness are empty,
    which lets a challenge such as `OP_TRUE` accept every block.
  * The signet merkle root is `ComputeMerkleRoot` over the txid of the
    coinbase with the rewritten commitment output and the txids of the other
    transactions (`ComputeModifiedMerkleRoot`, `signet.cpp:57-66`).
  * `to_spend` has version 0, lock time 0, one input spending the null
    outpoint with sequence 0 and the scriptSig `OP_0` followed by a push of
    the block's version, previous hash, signet merkle root and time
    (`signet.cpp:70-74, 109-115`), and one output of value 0 locked by the
    challenge. Those 72 bytes are the first 72 bytes of the header's
    serialization with the merkle root replaced (`signetBlockData`).
  * `to_sign` has version 0, lock time 0, one input spending output 0 of
    `to_spend` with sequence 0 and the solution's scriptSig and witness, and
    one output of value 0 locked by `OP_RETURN` (`signet.cpp:76-80, 116`).
  * `VerifyScript` runs on the solution's scriptSig and witness against the
    challenge, with the flags P2SH, WITNESS, DERSIG and NULLDUMMY
    (`BLOCK_SCRIPT_VERIFY_FLAGS`, `signet.cpp:28`), for input 0 of
    `to_sign`, spending `to_spend`'s output (`signet.cpp:139-150`). Here
    that is the tree's `verifyScript` with `signetScriptFlags`. The
    signature hashes read `to_sign`'s body only, so `to_sign` is passed in
    legacy form and the witness separately, as `verifyScript` takes it.

  `signetSolutionRule params` is the rule over blocks: it holds when the
  parameters carry no challenge, which is the case on every network but a
  signet (`signetSolutionRule_holds_of_none`), and otherwise when
  `checkSignetBlockSolution` accepts the block. Core runs the check only
  when `fCheckPOW` is set, which it is whenever a block is accepted.

  One failure path is reachable only by inputs Core cannot see, and it is
  stated rather than removed. Core's `ReadCompactSize` rejects a size above
  `MAX_SIZE`, 32 MiB; the tree's decoder does not, but a solution lies
  inside a block, which is far smaller, so a declared size that large fails
  here too for lack of bytes.

  The rewritten commitment script is never longer than the original
  (`clearSignetSection_length_le`): each token is written back in at most
  the bytes it occupied, since a push is re-encoded with the smallest
  length field and a token that does not read ends the script. So the
  rewritten script fits the `CountedList` bound the original carries, and
  `signetSolution?` builds the rewritten output from that proof, with no
  failure branch for a script that does not fit.

  Checked claims:
  * `signetSolutionRule_holds_of_none`: without a challenge the rule
    accepts every block.
  * `signetSolutionRule_holds_iff`: with a challenge, the rule holds exactly
    when `checkSignetBlockSolution` accepts the block.
  * `checkSignetBlockSolution_of_hash_eq_genesis`: a block whose header
    hashes to the genesis hash passes.
  * `signetBlockData_length`: the committed header data is at most 72
    bytes; it is exactly 72 (`Tests/SignetBlocks.lean`).
  * `Token.signetRewrite_length_le`: a token that reads is written back in
    at most the bytes it occupied in the script.
  * `clearSignetSection_length_le`, `clearSignetSection_length_lt`: the
    rewritten script is never longer than the script read, so the rewrite
    of a script's bytes fits the `CountedList` count bound.
-/

namespace BtcLean.Consensus

open BtcLean.Script BtcLean.Serialize BtcLean.Impl.BitcoinCore

/-- The four bytes that open the signet section of a witness commitment
(`SIGNET_HEADER`, `signet.cpp:26`). -/
def signetHeader : List UInt8 := [0xec, 0xc7, 0xda, 0xa2]

/-- The consensus flags of the signet solution check
(`BLOCK_SCRIPT_VERIFY_FLAGS`, `signet.cpp:28`): P2SH, WITNESS, DERSIG and
NULLDUMMY. -/
def signetScriptFlags : Flags where
  p2sh := true
  derSig := true
  nullDummy := true
  checkLockTimeVerify := false
  checkSequenceVerify := false
  witness := true
  taproot := false

/-- A token as `FetchAndClearCommitmentSection` writes it back: a nonempty
push as `CScript() << data`, any other token as its opcode byte. -/
def _root_.BtcLean.Script.Token.signetRewrite (t : Token) : List UInt8 :=
  if t.data = [] then [t.opcode] else pushEncoding t.data

/-- `FetchAndClearCommitmentSection` over the bytes of a script, given the
solution found so far: the solution, if a push longer than four bytes
opening with `signetHeader` was found, and the rewritten script. Tokenizing
stops at the first token that does not read. -/
def clearSignetSection (found : Option (List UInt8)) : List UInt8 → Option (List UInt8) × List UInt8
  | [] => (found, [])
  | op :: bytes =>
    match h : Token.read op bytes with
    | none => (found, [])
    | some (t, rest) =>
      have : rest.length < (op :: bytes).length := Token.read_progress h
      if found.isNone ∧ signetHeader.length < t.data.length ∧
          t.data.take signetHeader.length = signetHeader then
        let next := clearSignetSection (some (t.data.drop signetHeader.length)) rest
        (next.1, pushEncoding signetHeader ++ next.2)
      else
        let next := clearSignetSection found rest
        (next.1, t.signetRewrite ++ next.2)
termination_by bytes => bytes.length
decreasing_by all_goals (simp only [List.length_cons] at this ⊢; omega)

/-- A token that reads has a payload of at most 75 bytes, or one shorter than
`2 ^ (8 * w)`, where `w` is the width of its opcode's length field. -/
private theorem Token.read_data_length {op : UInt8} {bytes rest : List UInt8} {t : Token}
    (h : Token.read op bytes = some (t, rest)) :
    t.data.length ≤ 75 ∨ t.data.length < 2 ^ (8 * Token.lengthFieldSize op) := by
  unfold Token.read at h
  cases hf : decodeBitVecLE (Token.lengthFieldSize op) bytes with
  | none => simp [hf] at h
  | some pair =>
    obtain ⟨field, body⟩ := pair
    rw [hf] at h
    simp only [bind, Option.bind, pure] at h
    split_ifs at h with hn
    cases h
    unfold Token.directPushLength at hn ⊢
    split_ifs at hn ⊢ with hop
    · left
      simp only [Option.getD_some, List.length_take] at hn ⊢
      omega
    · right
      simp only [Option.getD_none, List.length_take] at hn ⊢
      have := field.isLt
      omega

/-- A token that reads is written back by `FetchAndClearCommitmentSection` in
at most as many bytes as it occupied in the script. -/
theorem _root_.BtcLean.Script.Token.signetRewrite_length_le {op : UInt8}
    {bytes rest : List UInt8} {t : Token} (h : Token.read op bytes = some (t, rest)) :
    t.signetRewrite.length ≤ t.byteSize := by
  have hd := Token.read_data_length h
  have hop := (Token.read_consumes h).1
  unfold Token.signetRewrite Token.byteSize
  split_ifs with he
  · simp only [List.length_singleton]
    omega
  · rw [hop]
    unfold pushEncoding Token.lengthFieldSize at *
    have hne : t.data.length ≠ 0 := by simpa using he
    dsimp only
    split_ifs at hd ⊢ <;> simp <;> omega

/-- The script `FetchAndClearCommitmentSection` writes back is never longer
than the script it reads. -/
theorem clearSignetSection_length_le (found : Option (List UInt8)) (bytes : List UInt8) :
    (clearSignetSection found bytes).2.length ≤ bytes.length := by
  fun_induction clearSignetSection found bytes with
  | case1 => simp
  | case2 => simp
  | case3 _ op bytes t rest h _ hcond next ih =>
    have hc := (Token.read_consumes h).2.2.2
    have hd : signetHeader.length < t.data.length := hcond.2.1
    have hheader : (pushEncoding signetHeader).length = 5 := by decide
    have hlen : signetHeader.length = 4 := rfl
    unfold Token.byteSize at hc
    simp only [next, List.length_append, hheader]
    omega
  | case4 _ op bytes t rest h _ _ next ih =>
    have hc := (Token.read_consumes h).2.2.2
    have hr := Token.signetRewrite_length_le h
    simp only [next, List.length_append]
    omega

/-- The script `FetchAndClearCommitmentSection` writes back from a script
fits the CompactSize count bound of a `CountedList`. -/
theorem clearSignetSection_length_lt (found : Option (List UInt8)) (script : Script) :
    (clearSignetSection found script.code.val).2.length < 2 ^ 64 :=
  (clearSignetSection_length_le found _).trans_lt script.code.property

/-- The bytes of the scriptPubKey at a position of a list of outputs, or no
bytes when there is no output there, fit the CompactSize count bound. -/
private theorem scriptAt_length_lt (outputs : List TxOut) (index : Nat) :
    (((outputs[index]?).map (·.scriptPubKey.code.val)).getD []).length < 2 ^ 64 := by
  cases outputs[index]? with
  | none => simp
  | some o => exact o.scriptPubKey.code.property

/-- The index of a coinbase's witness commitment output: the last output for
which `TxOut.witnessCommitment?` succeeds (`GetWitnessCommitmentIndex`). -/
def _root_.BtcLean.Tx.witnessCommitmentIndex? (coinbase : Tx) : Option Nat :=
  let outputs := coinbase.body.outputs.val
  (List.range outputs.length).reverse.find? fun i =>
    (outputs[i]?.bind TxOut.witnessCommitment?).isSome

/-- A transaction body with the scriptPubKey of output `index` replaced. -/
def _root_.BtcLean.TxBody.setOutputScript (body : TxBody) (index : Nat) (script : Script) :
    TxBody :=
  { body with
    outputs := ⟨body.outputs.val.modify index fun o => { o with scriptPubKey := script },
      by simpa using body.outputs.property⟩ }

/-- Parse a signet solution: a CompactSize-prefixed scriptSig, then a witness
stack, and nothing after them. -/
def decodeSignetSolution (solution : List UInt8) : Option (Script × WitnessStack) :=
  match Codec.decode (α := Script) solution with
  | none => none
  | some (scriptSig, rest) =>
    match Codec.decode (α := WitnessStack) rest with
    | some (witness, []) => some (scriptSig, witness)
    | _ => none

/-- What the signet check reads from a block's transactions
(`SignetTxs::Create` up to the merkle root): the solution's scriptSig and
witness, and the signet merkle root; `none` when the block has no
transaction, no witness commitment, or a solution that does not parse. -/
def signetSolution? (txs : List Tx) : Option (Script × WitnessStack × Hash256) :=
  match txs with
  | [] => none
  | coinbase :: rest =>
    match coinbase.witnessCommitmentIndex? with
    | none => none
    | some index =>
      let script := ((coinbase.body.outputs.val[index]?).map (·.scriptPubKey.code.val)).getD []
      let others := rest.map Tx.txid
      match hclear : clearSignetSection none script with
      | (none, _) =>
        some (⟨⟨[], by decide⟩⟩, ⟨[], by decide⟩, computeRoot (coinbase.txid :: others))
      | (some solution, rewritten) =>
        match decodeSignetSolution solution with
        | some (scriptSig, witness) =>
          let code : CountedList UInt8 := ⟨rewritten, by
            have hle := clearSignetSection_length_le none script
            rw [hclear] at hle
            exact hle.trans_lt (scriptAt_length_lt _ _)⟩
          some (scriptSig, witness,
            computeRoot ((coinbase.body.setOutputScript index ⟨code⟩).txid :: others))
        | none => none

/-- The bytes the signet challenge commits to: the block's version, previous
hash, the given merkle root and time, which are the first 72 bytes of the
header's serialization with the merkle root replaced. -/
def signetBlockData (header : BlockHeader) (root : Hash256) : List UInt8 :=
  (Codec.encode { header with merkleRoot := root }).take 72

/-- The committed header data is at most 72 bytes. -/
theorem signetBlockData_length (header : BlockHeader) (root : Hash256) :
    (signetBlockData header root).length ≤ 72 :=
  List.length_take_le _ _

private theorem pushEncoding_length_le (data : List UInt8) :
    (pushEncoding data).length ≤ data.length + 5 := by
  unfold pushEncoding
  dsimp only
  split_ifs <;> simp

/-- The scriptSig of `to_spend`: `OP_0` and a push of the committed header
data. -/
def signetToSpendScriptSig (header : BlockHeader) (root : Hash256) : Script :=
  ⟨⟨0x00 :: pushEncoding (signetBlockData header root), by
    have h1 := signetBlockData_length header root
    have h2 := pushEncoding_length_le (signetBlockData header root)
    simp only [List.length_cons]
    omega⟩⟩

/-- The body of `to_spend`: version 0, lock time 0, one input spending the
null outpoint with sequence 0 and the committed header data in its
scriptSig, and one output of value 0 locked by the challenge. -/
def signetToSpend (header : BlockHeader) (root : Hash256) (challenge : Script) : TxBody where
  version := 0
  inputs := ⟨[⟨OutPoint.null, signetToSpendScriptSig header root, 0⟩], by simp⟩
  outputs := ⟨[⟨0, challenge⟩], by simp⟩
  lockTime := 0

/-- The body of `to_sign`: version 0, lock time 0, one input spending output
0 of the transaction `toSpend` with sequence 0 and the solution's scriptSig,
and one output of value 0 locked by `OP_RETURN`. -/
def signetToSign (toSpend : Hash256) (scriptSig : Script) : TxBody where
  version := 0
  inputs := ⟨[⟨⟨toSpend, 0⟩, scriptSig, 0⟩], by simp⟩
  outputs := ⟨[⟨0, ⟨⟨[0x6a], by decide⟩⟩⟩], by decide⟩
  lockTime := 0

/-- `to_sign` has an input, so it is a legacy transaction. -/
theorem signetToSign_inputs_ne_nil (toSpend : Hash256) (scriptSig : Script) :
    (signetToSign toSpend scriptSig).inputs.val ≠ [] := by
  simp [signetToSign]

/-- Core's `CheckSignetBlockSolution` for the challenge `challenge` on a
network whose genesis header hashes to `genesisHash`: the genesis block
passes; otherwise the solution must parse and `verifyScript` must accept its
scriptSig and witness against the challenge, spending `to_spend`'s output
from `to_sign` under `signetScriptFlags`. -/
def checkSignetBlockSolution (genesisHash : Hash256) (challenge : Script) (b : Block) : Bool :=
  if b.header.hash = genesisHash then true else
  match signetSolution? b.txs.val with
  | none => false
  | some (scriptSig, witness, root) =>
    let toSpend := signetToSpend b.header root challenge
    let toSign := signetToSign toSpend.txid scriptSig
    spendVerdict (verifyScript signetScriptFlags
      ⟨[⟨0, challenge⟩], 0, .legacy toSign (signetToSign_inputs_ne_nil _ _)⟩
      scriptSig.code.val challenge.code.val (witness.val.map Subtype.val))

/-- A block whose header hashes to the genesis hash passes the signet
check. -/
theorem checkSignetBlockSolution_of_hash_eq_genesis {genesisHash : Hash256} (challenge : Script)
    {b : Block} (h : b.header.hash = genesisHash) :
    checkSignetBlockSolution genesisHash challenge b = true := by
  simp [checkSignetBlockSolution, h]

/-- The signet check under the chain parameters: `true` when they carry no
challenge, and otherwise `checkSignetBlockSolution` with their challenge and
genesis hash. -/
def signetSolutionCheck (params : ChainParams) (b : Block) : Bool :=
  match params.signetChallenge with
  | none => true
  | some challenge => checkSignetBlockSolution params.genesis.header.hash challenge b

/-- `bad-signet-blksig` (`validation.cpp:4011-4014`): on a network whose
parameters carry a signet challenge, the block carries a solution to it. -/
def signetSolutionRule (params : ChainParams) : Rule Block :=
  Rule.ofDecidable fun b => signetSolutionCheck params b = true

/-- Without a signet challenge, as on every network but a signet, the rule
accepts every block. -/
theorem signetSolutionRule_holds_of_none {params : ChainParams}
    (h : params.signetChallenge = none) (b : Block) : (signetSolutionRule params).Holds b := by
  simp [signetSolutionRule, Rule.ofDecidable, signetSolutionCheck, h]

/-- With a signet challenge, the rule holds exactly when
`checkSignetBlockSolution` accepts the block under that challenge and the
network's genesis hash. -/
theorem signetSolutionRule_holds_iff {params : ChainParams} {challenge : Script}
    (h : params.signetChallenge = some challenge) (b : Block) :
    (signetSolutionRule params).Holds b ↔
      checkSignetBlockSolution params.genesis.header.hash challenge b = true := by
  simp [signetSolutionRule, Rule.ofDecidable, signetSolutionCheck, h]

/-- On mainnet the signet rule accepts every block. -/
theorem mainnet_signetSolutionRule_holds (b : Block) :
    (signetSolutionRule ChainParams.mainnet).Holds b :=
  signetSolutionRule_holds_of_none rfl b

end BtcLean.Consensus
