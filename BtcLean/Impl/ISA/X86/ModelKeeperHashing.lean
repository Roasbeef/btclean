import BtcLean.Impl.ISA.X86.ModelEveryHashes
import BtcLean.Impl.ISA.X86.ModelKeeperAgrees

/-!
  # btcd with a signature cache and without cached hashes for many inputs on x86-64

  btcd's block validation passes its signature cache with every input. It passes a nil pointer for
  the cached hashes if the transaction has no witness data. Such a transaction can have thousands
  of inputs.

  Checked claims:
  * For every spend of a transaction that fits in a block, btcd with the signature cache of the
    example and without cached hashes accepts it if and only if the full Script check does. No two
    inputs spend the same outpoint, and a spend of an active Taproot output has no witness.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.ISA.Spend (WitnessFits versionOneScript)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script
open BtcLean.Serialize

variable {i : Nat} {input : TxIn} {sig pk : List UInt8} {flags : Script.Flags} {f : Flags}
  {coins : List Coin} {tx : Tx} {coin : Coin}

/-- In the example, btcd with the signature cache of the example and without cached hashes accepts
a spend if and only if the full Script check does. The transaction can have any number of inputs,
and the caller passes a fetcher that finds the output of each one. The two scripts have at most
10,000 bytes each, and pushes can be incomplete. The scripts of all spent outputs have at most 320
MiB together. -/
theorem engine_agrees_hashing_cached (bounds : Spend.TxLimits tx.body)
    (apart : (tx.body.inputs.val.map TxIn.prevout).Nodup)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (first : sig.length ≤ 10000) (second : pk.length ≤ 10000)
    (long : (coins.map (·.output.scriptPubKey.code.val)).flatten.length ≤ 5 * 2 ^ 26)
    (short : ∀ coin ∈ coins, coin.output.scriptPubKey.code.val.length ≤ 4000000)
    (paired : flags.witness = true → flags.p2sh = true)
    (fits : WitnessFits (tx.inputWitness i))
    (bare : ∀ key, flags.witness = true ∧ flags.taproot = true → key.length = 32 →
      pk = versionOneScript key → tx.inputWitness i = []) :
    Agrees permissions (Services.loopLibrary arena) Relied Fixed (Lasting Relied old)
      respond (stocked tx.body i input sig pk (tx.inputWitness i)
        (.every (coins.map Coin.output)))
      (asking flags i pk (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec 0
        keeper) f old 0 0x400000 0xc000 (word sig.length) sig (scriptCheck flags coins i tx) := by
  have l := fits_of bounds selected left first second
  have small : (tx.inputWitness i).flatten.length ≤ 2 ^ 40 := fits.flatten.trans (by decide)
  have r := ledge_room fits.count small
  obtain ⟨g, more⟩ := witness_supplies_at (given := .every (coins.map Coin.output)) costs.stack l r
  have late := every_late (outs := coins.map Coin.output) (depth := 3384)
    (room := 10000 * levy + 2 * 10 ^ 13) (flags := flags) (f := f) (sc := keeper)
    (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec) l r apart
    (by rw [List.length_map]; exact ordered)
    (by rw [LedgerFixture.locks, List.map_map]; exact long)
    (fun out mem => by obtain ⟨one, own, rfl⟩ := List.mem_map.mp mem; exact short one own)
    (by decide) (by decide) (by decide)
  refine ((script_caller (sc := keeper) l r).agreesMade (a := seat 3384) (ra := 0x400000)
    (spare := 2 * 10 ^ 13) (wit := ledge) (room := (tx.inputWitness i).length) (script_errors l r)
    (fun good1 good2 => ?_) g more copy_cheap (fun _ => long_witness (stocked_few r))
    (nested_reserve (by decide)) ordered selected spent left right (sc := keeper) (fee := costs)
    (dc := 0) (d := 264) (feeC := 0) (checkFee := 0) (F := levy) (base := 2 ^ 30)
    (need := 2200 + costs.stack) (c := spares)
    (items := WitnessFixture.things ledge (tx.inputWitness i) (tx.inputWitness i).length)
    (protect := Fixed) (I := Lasting Relied old) (lib := Services.loopLibrary arena) (H := heap)
    (coins := coins) (input := input) (coin := coin) rfl rfl
    (fun K m => ((Services.loop_services usable 264).guarded.signing K m).verifies)
    (fun _ => ⟨entries, keeper_made l r⟩) :)
  refine ⟨witness_caller (ctx := ⟨coins.map Coin.output, i, tx⟩) (depth := 3384)
      (n := 10000 * levy + 2 * 10 ^ 13) l r rfl good1.2 good2.2 paired rfl (by decide) (by decide),
    spend_services l r,
    fun _ => stocked_arguments (ctx := ⟨coins.map Coin.output, i, tx⟩) l r small rfl rfl
      (UInt64.ofBitVec_toBitVec _),
    fun _ _ _ => .inr ⟨_, _, _, _, _, _, _, late⟩, fun key on nil size eq => ?_⟩
  refine ⟨fun present => absurd rfl present, fun _ some' => absurd ?_ some'⟩
  rw [bare key on size eq]
  rfl

end BtcLean.Impl.ISA.X86.Model
