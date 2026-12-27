import BtcLean.Impl.ISA.Spend.EveryFour
import BtcLean.Impl.ISA.X86.ModelKeeperHashing

/-!
  # All four binaries on a block, with the caller of btcd's block validation

  btcd's block validation computes the signature hashes of a transaction once and passes them to
  every call of NewEngine. It does this only if the rules for witness programs are active and the
  transaction has witness data. Otherwise it passes nil, and NewEngine computes the hashes if it
  needs them. This file covers both callers. Each one also passes btcd's signature cache, whose code
  runs too. Core gets its precomputed data in every case.

  Checked claims:
  * `validated`: for every input of a transaction in a block, btcd gives the verdict of the Script
    rule on both processors, with the hashes that block validation passes.
  * `validate_every_four`: if the Script rule accepts every input of a transaction in a block, then
    btcd accepts each of them on both processors, with the hashes that block validation passes, and
    Core returns the same judgment. No condition on the size of a script or of a witness remains.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Serialize

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin}

/-- btcd's block validation passes cached hashes for this transaction: the rules for witness
programs are active, and an input has a witness. -/
def cached (flags : Script.Flags) (tx : Tx) : Bool :=
  flags.witness && (List.range tx.body.inputs.val.length).any fun k =>
    !(tx.inputWitness k).isEmpty

/-- Without cached hashes, no input has a witness under the rules for witness programs. -/
theorem no_witness (nil : cached flags tx = false) (on : flags.witness = true)
    (selected : tx.body.inputs.val[i]? = some input) : tx.inputWitness i = [] := by
  have lt := (List.getElem?_eq_some_iff.mp selected).choose
  rw [cached, on, Bool.true_and, List.any_eq_false] at nil
  simpa using nil i (List.mem_range.mpr lt)

/-- btcd on RV64 runs NewEngine and Execute on the spend and gives the verdict `ok`. The caller
passes the cached hashes if `some'` holds, and nil otherwise. It also passes a signature cache. The
hash functions are the linked code. -/
def ValidatedRV64 (some' : Bool) (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (link : Word) (ok : Bool) : Prop :=
  let ctx : SpendContext := ⟨coins.map Coin.output, i, tx⟩
  let scene := RV64.Model.spending tx i input coin coins true
  RV64.NewEngine.Implements RV64.Model.permissions
    (RV64.Runtime.runtime RV64.Model.permissions RV64.Model.arena) RV64.Model.respond
    [RV64.Runtime.fetchBase] (RV64.Model.calling some' scene flags ctx.amount.toBitVec link)
    scene.whole RV64.Model.root ok

/-- btcd on x86-64 does the same, also with a signature cache. Without cached hashes, the caller
passes a fetcher that finds the output of every input. -/
def ValidatedX86 (some' : Bool) (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (f : X86.Flags) (ok : Bool) : Prop :=
  let ctx : SpendContext := ⟨coins.map Coin.output, i, tx⟩
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let outs := coins.map Coin.output
  X86.NewEngine.Implements X86.Model.permissions X86.Model.runtime
    X86.Model.Relied X86.Model.Fixed (X86.OpCheckSig.Lasting X86.Model.Relied X86.Model.old)
    X86.Model.respond
    (X86.Model.placed tx.body i input sig pk (tx.inputWitness i)
      (bif some' then .one (outs, coin.output.value.toBitVec) else .every outs))
    (X86.Model.asking flags i pk ctx.amount.toBitVec
      (bif some' then WitnessFixture.cache X86.Model.ledge else 0) X86.Model.keeper) f
    X86.Model.old X86.Model.tls 0x400000 (X86.Model.place sig) (word sig.length) sig ok

/-- For every spend in range, btcd gives the verdict of the Script rule on both processors, with
the hashes that its block validation passes. No two inputs spend the same outpoint. -/
theorem validated (h : SpendInRange coins i tx input coin)
    (apart : (tx.body.inputs.val.map TxIn.prevout).Nodup)
    (paired : flags.witness = true → flags.p2sh = true) {link : Word}
    (even : link &&& ~~~1 = link) (f : X86.Flags) :
    ValidatedRV64 (cached flags tx) flags coins i tx input coin link
        (scriptCheck flags coins i tx) ∧
      ValidatedX86 (cached flags tx) flags coins i tx input coin f
        (scriptCheck flags coins i tx) := by
  have long : (coins.map (·.output.scriptPubKey.code.val)).flatten.length ≤ 327680000 := by
    have := h.outputs.total
    rwa [List.map_map] at this
  constructor
  · unfold ValidatedRV64 RV64.Model.Scene.whole
    dsimp only
    split
    · rename_i short
      exact RV64.Model.hashing_code _ h.limits h.selected h.spent h.ordered short h.locking h.fits
        (fun nil => ⟨apart, long.trans (by decide), fun on some' =>
          absurd (no_witness nil on.1 h.selected) some'⟩) paired even true
    · rename_i more
      have refused (cache purse object : Word) := (RV64.Model.distant_code
        (c := RV64.Model.spending tx i input coin coins true) (flags := flags)
        (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)
        (cache := cache) (purse := purse) (object := object)
        (methods := [RV64.Runtime.fetchBase]) h.limits h.selected h.locking h.fits even rfl
        h.ordered h.spent rfl (Nat.lt_of_not_le more))
      cases cached flags tx <;> exact refused _ _ _
  unfold ValidatedX86
  dsimp only
  refine X86.NewEngine.Agrees.placed h.limits h.selected rfl h.locking h.fits ?_
  unfold X86.Model.placed X86.Model.place
  split
  · rename_i short
    cases nil : cached flags tx with
    | true =>
      exact X86.Model.engine_agrees_cached h.limits h.ordered h.selected h.spent rfl rfl short
        h.locking paired h.fits nofun fun _ _ _ _ => rfl
    | false =>
      exact X86.Model.engine_agrees_hashing_cached h.limits apart h.ordered h.selected h.spent rfl
        rfl short h.locking (long.trans (by decide)) (fun c mem =>
          (h.outputs.each _ (List.mem_map_of_mem mem)).trans (by decide)) paired h.fits
        fun _ on _ _ => no_witness nil on.1 h.selected
  · rename_i more
    exact X86.Model.engine_refuses_far h.limits h.ordered h.selected h.spent rfl rfl
      (Nat.lt_of_not_le more) h.locking h.fits

/-- All four binaries accept every input of every transaction in a block that the Script check
accepts. btcd gets the signature hashes that its block validation passes. The premises are
consensus rules: the weight limit of the block, no two inputs with the same outpoint, one coin for
each input, a valid spend for each input, and an amount that is not negative. -/
theorem validate_every_four {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (apart : (tx.body.inputs.val.map TxIn.prevout).Nodup)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (valid : ∀ k < tx.body.inputs.val.length, scriptCheck flags coins k tx = true)
    (paired : flags.witness = true → flags.p2sh = true) {link : Word}
    (even : link &&& ~~~1 = link) (f g : X86.Flags) :
    ValidatedRV64 (cached flags tx) flags coins i tx input coin link true ∧
      ValidatedX86 (cached flags tx) flags coins i tx input coin f true ∧
      CoreRV64 flags coins i tx input coin ∧ CoreX86 flags coins i tx input coin g := by
  have range := SpendInRange.of_valid weight member ordered selected spent amount valid
  have btcd := validated range apart paired even f
  rw [valid i (List.getElem?_eq_some_iff.mp selected).choose] at btcd
  exact ⟨btcd.1, btcd.2, (agree_every_four range paired even f g).2.2⟩

end BtcLean.Impl.ISA.Spend
