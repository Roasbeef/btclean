import BtcLean.Impl.ISA.X86.EngineAgrees
import BtcLean.Impl.ISA.X86.ModelEngineNested
import BtcLean.Impl.ISA.X86.ModelRefusal
import BtcLean.Impl.ISA.X86.ModelScriptErrors
import BtcLean.Impl.ISA.X86.ModelStockedTaproot

/-!
  # btcd agrees with the Script check in one concrete memory on x86-64

  One memory with the linked program and one runtime meet all premises of the theorem for every
  kind of spend. So these premises hold together, and the theorem says something about btcd.

  Checked claims:
  * For every spend that fits in the example, btcd accepts it if and only if the full Script
    check does. The last push of a script can be incomplete. A witness program can have any
    version, and the caller can pass a fetcher for spent outputs. For Taproot this covers the key
    path and every tapscript. The witness is any one that fits in a block, so a P2WSH script can
    also start with more items than the stack may hold after an opcode.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Spend (WitnessFits versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {f : Flags} {coins : List Coin} {tx : Tx}
  {coin : Coin} {amount cache : Word} {given : Given} {sc : Word}

/-- The example has everything that the different kinds of spends need. -/
theorem spend_services (l : Fits body i input sig pk) (r : Room ledge items) :
    SpendServices permissions Relied respond (stocked body i input sig pk items given)
      (asking flags i pk amount cache sc) f old tls pk := by
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded Relied old (stocked body i input sig pk items given) base text
        (UserSpan permissions.executable base text.size) :=
    stocked_symbol r (symbol_root (List.mem_append_left data mem)) (coded l mem)
  have table : Loaded Relied old (stocked body i input sig pk items given) btcdAMD64ErrorITabBase
      btcdAMD64ErrorITab (UserSpan permissions.readable _ btcdAMD64ErrorITab.size) :=
    have mem : (btcdAMD64ErrorITabBase, btcdAMD64ErrorITab) ∈ data := by simp [data, constants]
    stocked_symbol r (symbol_root (List.mem_append_right code mem)) (described l mem)
  exact {
    deep := stocked_redeem l r
    nothing := box_anywhere fun _ => relied_fixed
    helpers := ⟨image (by simp [code, engine]), image (by simp [code, engine]),
      image (by simp [code, OpCheckSig.texts]), table⟩
    box := refusal_runtime (stocked_used l r) fun _ => relied_busy
    code := stocked_push l r
    answers := fun _ _ few => push_runtime (stocked_used l r) few fun _ => relied_busy
    present := fun _ => by change (0x9000 : Word) ≠ 0; decide
    blocks := user_blocks }

/-- In the example, btcd accepts a spend if and only if the full Script check does. The two
scripts have at most 10,000 bytes each, and pushes can be incomplete. A witness program can have any
version. The caller passes nil or a fetcher for one output, and for a Taproot output it passes a
fetcher that knows the spent outputs. The witness is any one that fits in a block. -/
theorem engine_agrees_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (first : sig.length ≤ 10000) (second : pk.length ≤ 10000)
    (paired : flags.witness = true → flags.p2sh = true)
    (fits : WitnessFits (tx.inputWitness i)) (plain : ∀ outs, given ≠ .every outs)
    (fetcher : ∀ key, flags.witness = true ∧ flags.taproot = true → key.length = 32 →
      pk = versionOneScript key →
        given = .one (coins.map Coin.output, coin.output.value.toBitVec)) :
    Agrees permissions linkedLibrary Relied Fixed (Lasting Relied old)
      respond (stocked tx.body i input sig pk (tx.inputWitness i) given) (asking flags i pk
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec) f old tls 0x400000 0xc000
      (word sig.length) sig (scriptCheck flags coins i tx) := by
  have l := fits_of bounds selected left first second
  have small : (tx.inputWitness i).flatten.length ≤ 2 ^ 40 := fits.flatten.trans (by decide)
  have r := ledge_room fits.count small
  obtain ⟨g, more⟩ := witness_supplies_at (given := given) costs.stack (by decide) l r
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
    fun _ ver _ => .inl ⟨stocked_hashes (ctx := ⟨coins.map Coin.output, i, tx⟩) r small ver,
      stocked_fetching plain l r (by decide) (by decide)⟩, fun key on nil size eq => ?_⟩
  subst nil eq
  obtain rfl := fetcher key on size rfl
  refine ⟨fun _ => ?_, fun nil => absurd nil (show WitnessFixture.cache ledge ≠ 0 by decide)⟩
  have coin' : (⟨coins.map Coin.output, i, tx⟩ : SpendContext).spentOutputs[i]? =
      some coin.output := by simp [spent]
  have worth : (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec =
      coin.output.value.toBitVec := by simp [SpendContext.amount, spent]
  obtain ⟨call, extra, most, least, lengths, supplies, tapscript, budget⟩ :=
    stocked_paths (one := (coins.map Coin.output, coin.output.value.toBitVec)) l r fits
  refine ⟨_, _, _, _, _, _, _, call, extra, most, stocked_fetches l r (by decide) (by decide),
    supplies, ?_, tapscript, budget⟩
  rw [worth]
  exact stocked_given (ctx := ⟨coins.map Coin.output, i, tx⟩) l r least lengths rfl coin' right size

end BtcLean.Impl.ISA.X86.Model
