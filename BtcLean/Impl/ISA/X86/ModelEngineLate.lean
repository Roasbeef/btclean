import BtcLean.Impl.ISA.X86.ModelEngineAgrees
import BtcLean.Impl.ISA.X86.ModelLateHashes

/-!
  # btcd agrees with the Script check without cached hashes in one memory on x86-64

  btcd's block validation passes a nil pointer for the cached hashes if the
  transaction has no witness data. NewEngine then computes the hashes if it finds
  a witness program. The example memory with a nil pointer meets every premise of
  the theorem for this case, so these premises hold together.

  Checked claims:
  * For every spend of a transaction with one input that fits in the example, btcd
    accepts it without cached hashes if and only if the full Script check does. The
    spend can have a witness. A witness program can have any version.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.ISA.SigHashes (NullPoint)
open BtcLean.Impl.ISA.Spend (WitnessFits versionOneScript)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script
open BtcLean.Serialize

variable {i : Nat} {input : TxIn} {sig pk : List UInt8} {flags : Script.Flags} {f : Flags}
  {coins : List Coin} {tx : Tx} {coin : Coin}

/-- In the example, btcd accepts a spend without cached hashes if and only if the full Script check
does. The transaction has one input, and the caller passes a fetcher that knows the spent output.
The two scripts have at most 10,000 bytes each, and pushes can be incomplete. A Taproot spend with a
witness has a regular outpoint. The witness is any one that fits in a block. -/
theorem engine_agrees_late (bounds : Spend.TxLimits tx.body)
    (single : tx.body.inputs.val.length = 1) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (first : sig.length ≤ 10000) (second : pk.length ≤ 10000)
    (paired : flags.witness = true → flags.p2sh = true)
    (fits : WitnessFits (tx.inputWitness i))
    (taproot : ∀ key, flags.witness = true ∧ flags.taproot = true → key.length = 32 →
      pk = versionOneScript key → tx.inputWitness i ≠ [] → ¬NullPoint input.prevout) :
    Agrees permissions linkedLibrary Relied Fixed (Lasting Relied old)
      respond (stocked tx.body i input sig pk (tx.inputWitness i) (lateGiven coin.output))
      (asking flags i pk (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec 0) f old
      tls 0x400000 0xc000 (word sig.length) sig (scriptCheck flags coins i tx) := by
  have l := fits_of bounds selected left first second
  have small : (tx.inputWitness i).flatten.length ≤ 2 ^ 40 := fits.flatten.trans (by decide)
  have r := ledge_room fits.count small
  obtain ⟨g, more⟩ := witness_supplies_at (given := lateGiven coin.output) costs.stack
    (by decide) l r
  have outs : coins.map Coin.output = [coin.output] := by
    obtain ⟨one, rfl⟩ := List.length_eq_one_iff.mp (ordered.trans single)
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp spent
    simp
  have late := stocked_late (depth := 4272) (room := 10000 * levy + purse)
    (flags := flags) (f := f) (sc := 0)
    (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec) l r single right
    (by decide) (by decide) (by decide)
  rw [← outs] at late
  refine (script_caller l r).agrees (a := seat 4272) (ra := 0x400000) (spare := purse)
    (wit := ledge) (room := (tx.inputWitness i).length) (script_errors l r) (fun good1 good2 => ?_)
    g more copy_cheap
    (fun _ => long_witness (stocked_few r)) (nested_reserve (by decide)) ordered selected spent
    left right
  refine ⟨witness_caller (ctx := ⟨coins.map Coin.output, i, tx⟩) (depth := 4272)
      (n := 10000 * levy + purse) l r rfl good1.2 good2.2 paired rfl (by decide) (by decide),
    spend_services l r,
    fun _ => stocked_arguments (ctx := ⟨coins.map Coin.output, i, tx⟩) l r small rfl rfl
      (UInt64.ofBitVec_toBitVec _),
    fun _ _ _ => .inr ⟨_, _, _, _, _, _, _, late⟩, fun key on nil size eq => ?_⟩
  subst nil eq
  refine ⟨fun present => absurd rfl present, fun _ some_ => ?_⟩
  have some' : tx.inputWitness i ≠ [] := by
    rintro none
    rw [none] at some_
    exact some_ rfl
  have regular := taproot key on size rfl some'
  obtain ⟨call, extra, most, least, lengths, supplies, tapscript, budget⟩ :=
    stocked_paths (one := ([coin.output], coin.output.value.toBitVec)) l r fits
  refine ⟨fun x mem _ => WitnessFixture.things_present r le_rfl x mem, fun one at_ => ?_, call,
    extra, most, least, fun x mem => lengths _ ?_, supplies, tapscript, budget⟩
  · obtain rfl := Option.some.inj (selected.symm.trans at_)
    exact regular
  rw [← WitnessFixture.things_bytes (base := ledge) (items := tx.inputWitness i), List.mem_reverse]
  exact List.mem_map_of_mem mem

end BtcLean.Impl.ISA.X86.Model
