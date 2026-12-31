import BtcLean.Consensus.ConnectBlockFast
import BtcLean.Consensus.WaystoneChain
import Tests.ConnectBlock
import Tests.Wayscript
import Tests.BlockRules

/-!
  # Waystone at the activation boundary

  Each candidate has a BIP34 coinbase, a BIP141 commitment to its actual
  witness data and a header at the synthetic chain's easy difficulty.
  Only the selected script rule can distinguish the fork from the base
  network on the same block. The independent signatures use seeded coins.
  A second family creates and spends a P2MR output in one block on a
  complete chain from genesis.
-/

namespace Tests.WaystoneConsensus

open BtcLean BtcLean.Consensus BtcLean.Serialize Tests.ConnectBlock

set_option linter.hashCommand false

private def active : ChainParams := { testParams with waystoneHeight := some 102 }

private def future : ChainParams := { testParams with waystoneHeight := some 103 }

#guard [ChainParams.mainnet, .testnet3, .testnet4, .signet, .regtest].all
  (fun p => p.waystoneHeight.isNone)
#guard !active.waystoneActive 101 && active.waystoneActive 102 && active.waystoneActive 103

-- Include the height in the coinbase and commit to the actual transactions
-- after each mutation. No witness failure can be masked by a stale header.
private def candidate (rest : List Tx) : Block :=
  let cb : SegwitInput :=
    ⟨input OutPoint.null (coinbaseHeightPrefix 102 ++ [0]),
      ⟨[⟨List.replicate 32 0, by simp⟩], by simp⟩⟩
  let commitment := out 0 (GoldenVectors.commitmentHeader ++ (BlockRules.validCommitment rest).val)
  let coinbase := Tx.segwit 2 ⟨[cb], by simp⟩ ⟨[out 5_000_000_000 opTrue, commitment], by simp⟩ 0
    ⟨cb, by simp, by simp [WitnessStack.NonEmpty, cb]⟩
  blockOn tip 102 (coinbase :: rest)

private def result {α : Type} : Except String α → String
  | .ok _ => "ok"
  | .error e => e

-- Seed the two outpoints used by the Go signer, then let both validators
-- reconstruct the spent outputs in transaction order.
private def signed (v : String × String × String) (changed : Bool) : Bool := Id.run do
  let some ctx := Wayscript.signedSpend? v changed | return false
  let coins := (ctx.tx.body.inputs.val.zip ctx.spentOutputs).foldl
    (fun (m : CoinMap) pair => m.insert pair.1.prevout ⟨pair.2, ⟨0, false⟩⟩) ∅
  let fast : FastChainState := ⟨state.headers, coins⟩
  let s := fast.toChainState
  let b := candidate [ctx.tx]
  let want := if changed then "scripts" else "ok"
  let tc : TxContext := ⟨s.height, b.header.time.toNat, 0⟩
  let applyAt := fun p : ChainParams =>
    (s.utxos.applyChecked (p.scriptCheckAt s.height b.header.hash) tc ctx.tx).isSome
  return applyAt future && applyAt active == !changed &&
    result (connectBlockVerdict testPow testParams s b) == "ok" &&
    result (connectBlockVerdict testPow future s b) == "ok" &&
    result (connectBlockVerdict testPow active s b) == want &&
    result (fastConnectBlockVerdict testPow active fast b) == want

#guard Wayscript.vectors.all fun v => signed v false && signed v true

private def inBlock (version : UInt8) (committed revealed : List UInt8) : Option Block := do
  let root := Script.Taproot.tapLeafHash version committed
  let funding := tx 2 [input coin1 []] [out 40000 ([0x52, 32] ++ root)]
  let scriptBytes ← CountedList.ofList? revealed
  let spendInput : SegwitInput := ⟨input ⟨funding.txid, 0⟩ [],
    ⟨[scriptBytes, ⟨[version], by simp⟩], by simp⟩⟩
  let spending := Tx.segwit 2 ⟨[spendInput], by simp⟩ ⟨[out 30000 opTrue], by simp⟩ 0
    ⟨spendInput, by simp, by simp [WitnessStack.NonEmpty, spendInput]⟩
  return candidate [funding, spending]

private def boundary : Bool := Id.run do
  let some goodBlock := inBlock 0xc2 [0x51] [0x51] | return false
  let some falseLeaf := inBlock 0xc2 [0] [0] | return false
  let some mismatch := inBlock 0xc2 [0] [0x51] | return false
  let some unknown := inBlock 0xc0 [0x6a] [0x6a] | return false
  let some badUnknown := inBlock 0xc0 [0x6a] [0] | return false
  -- A block hash exception disabling WITNESS must still select the old rule.
  let flags :=
    { active.scriptFlags with exceptions := [(falseLeaf.header.hash, Script.Flags.none)] }
  let excepted := { active with scriptFlags := flags }
  let check := fun b => result (connectBlockVerdict testPow active state b)
  let chain := fun b => genesisBlock :: early ++ [b]
  return check goodBlock == "ok" && check unknown == "ok" &&
    check falseLeaf == "scripts" && check mismatch == "scripts" && check badUnknown == "scripts" &&
    result (connectBlockVerdict testPow excepted state falseLeaf) == "ok" &&
    result (connectBlockVerdict testPow excepted state mismatch) == "scripts" &&
    checkValidChain testPow future (chain falseLeaf) &&
    !checkValidChain testPow active (chain falseLeaf) &&
    checkValidChain testPow active (chain goodBlock) &&
    (fastConnectBlocks testPow active (.genesis active) (early ++ [goodBlock])).isSome &&
    (fastConnectBlocks testPow active (.genesis active) (early ++ [falseLeaf])).isNone

#guard boundary

end Tests.WaystoneConsensus
