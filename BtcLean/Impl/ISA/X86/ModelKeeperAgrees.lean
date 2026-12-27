import BtcLean.Impl.ISA.X86.ModelEngineAgrees
import BtcLean.Impl.ISA.X86.ModelKeeper
import BtcLean.Impl.ISA.X86.SigCacheMadeAgrees

/-!
  # btcd agrees with the Script check in the example with a signature cache on x86-64

  btcd's block validation gives NewEngine a signature cache from NewSigCache. The caller of the
  example passes the cache of the example memory in R9. CheckSignature then runs Exists and Add
  from their linked code, and only the lock, the map and the atomic additions of the runtime are
  served by the example library.

  Checked claims:
  * For every spend that fits in the example, btcd with this signature cache accepts it if and
    only if the full Script check does. This covers the same spends as the example without a
    cache: incomplete pushes, every witness version, fetchers for spent outputs, and the key path
    and every tapscript of Taproot.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Script
open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Spend (WitnessFits versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Impl.ISA.X86.SigCache (TapCache)

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {f : Flags} {coins : List Coin} {tx : Tx}
  {coin : Coin} {given : Given}

/-- The BIP340 check of the example allows its signature cache. -/
theorem keeper_tap (l : Fits body i input sig pk) (r : WitnessFixture.Room ledge items)
    {most call : Nat} :
    TapCache permissions (Services.loopLibrary arena) heap (costs.stack + 128) most call
      (Lasting Relied old) (stocked body i input sig pk items given) keeper := by
  have signing := (Services.loop_services usable 0).guarded.signing (fun _ => True) fun _ => 0
  have tap := TapCache.held (dc := 280 + 0) (feeC := 6 * 0)
    (Services.schnorr_services (p := permissions) (A := arena) (depth := 264) (most := most)
      (fee := call)).guarded signing.copies
    (SigCache.Made.given fun _ => ⟨entries, keeper_made (given := given) l r⟩)
    fun _ => keeper_code l r (by simp [code, OpCheckSig.texts])
  rwa [show 6 * 0 + call + 6 * 0 = call by omega,
    show 264 + (280 + 0) + 264 = costs.stack + 128 by decide] at tap

/-- In the example, btcd with the signature cache of the example accepts a spend if and only if
the full Script check does. The two scripts have at most 10,000 bytes each, and pushes can be
incomplete. A witness program can have any version. The caller passes nil or a fetcher for one
output, and for a Taproot output it passes a fetcher that knows the spent outputs. The witness is
any one that fits in a block. -/
theorem engine_agrees_cached (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (first : sig.length ≤ 10000) (second : pk.length ≤ 10000)
    (paired : flags.witness = true → flags.p2sh = true)
    (fits : WitnessFits (tx.inputWitness i)) (plain : ∀ outs, given ≠ .every outs)
    (fetcher : ∀ key, flags.witness = true ∧ flags.taproot = true → key.length = 32 →
      pk = versionOneScript key →
        given = .one (coins.map Coin.output, coin.output.value.toBitVec)) :
    Agrees permissions (Services.loopLibrary arena) Relied Fixed (Lasting Relied old)
      respond (stocked tx.body i input sig pk (tx.inputWitness i) given) (asking flags i pk
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec (sc := keeper)) f old 0
      0x400000 0xc000 (word sig.length) sig (scriptCheck flags coins i tx) := by
  have l := fits_of bounds selected left first second
  have small : (tx.inputWitness i).flatten.length ≤ 2 ^ 40 := fits.flatten.trans (by decide)
  have r := ledge_room fits.count small
  obtain ⟨g, more⟩ := witness_supplies_at (given := given) costs.stack l r
  have c := script_caller (sc := keeper) (flags := flags) (f := f)
    (cache := WitnessFixture.cache ledge)
    (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)
    (given := given) l r
  refine (c.agreesMade (a := seat 3384) (ra := 0x400000)
    (spare := purse) (wit := ledge) (room := (tx.inputWitness i).length) (script_errors l r)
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
    supplies, ?_, tapscript, budget, keeper_tap l r⟩
  rw [worth]
  exact stocked_given (ctx := ⟨coins.map Coin.output, i, tx⟩) l r least lengths rfl coin' right
    size

end BtcLean.Impl.ISA.X86.Model
