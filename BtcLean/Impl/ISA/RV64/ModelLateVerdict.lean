import BtcLean.Impl.ISA.RV64.EngineLateAgrees
import BtcLean.Impl.ISA.RV64.ModelLate
import BtcLean.Impl.ISA.RV64.ModelVerdict

/-!
  # A caller without cached hashes in the example, against the full Script check on RV64

  btcd's block validation passes nil for the cached signature hashes of a
  transaction without witness data. It gives NewEngine a fetcher for the spent
  outputs. This file states the result of NewEngine and Execute for such a
  caller and a concrete memory. The Go runtime, the fetcher and the hash and
  signature functions are two concrete libraries: `respond` answers the first
  allocations of NewEngine, and `library arena` answers all later calls.

  Checked claims:
  * `late_example`: the two calls accept exactly if the Script rule
    `scriptCheck` accepts.
  * `late_spend`: every spend in range has such a memory. The inputs of the
    transaction spend different outpoints, and the scripts of the spent outputs
    have at most 1 MiB together. A spend of an active Taproot output has an
    empty witness.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

variable {c : Scene} {flags : Script.Flags} {link : Word} {coins : List Coin} {tx : Tx}
  {coin : Coin}

/-- NewEngine and Execute on the example, against the full Script check. The caller passes no
cached hashes, and it gives a fetcher for all spent outputs. -/
theorem late_example (l : c.Fits) (paired : flags.witness = true → flags.p2sh = true)
    (even : link &&& ~~~1 = link) (body : tx.body = c.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (outs : c.outs = coins.map Coin.output) (spends : c.Spends)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness c.index = c.items) (empty : Taproots flags c.pk → c.items = []) :
    let ctx : SpendContext := ⟨coins.map Coin.output, c.index, tx⟩
    AgreesLate permissions (library arena) respond []
      (supplying c flags ctx.amount.toBitVec link) c.start root
      (scriptCheck flags coins c.index tx) := by
  intro ctx
  by_cases early : ((flags.p2sh && isPayToScriptHash c.pk) = true ∧ isPushOnly c.sig = false) ∨
      ¬Spend.Parses c.sig ∨ ¬Spend.Parses c.pk ∨ c.sig = [] ∧ c.pk = []
  · exact (early_example l even body ordered spent pk rfl early).late
  push Not at early
  obtain ⟨-, left, right, some'⟩ := early
  obtain ⟨_, index, input, output, items, all⟩ := c
  subst body
  set c : Scene := ⟨tx.body, index, input, output, items, all⟩ with here
  have h := caller (ctx := ctx) (amount := ctx.amount.toBitVec) (purse := Scene.ledger)
    (object := Scene.finder) (cache := 0) (n := 10000 * fee + rest) (depth := 0x3000) (k := 6081)
    l left right paired even rfl rfl witness (by decide) (by decide) (by decide)
    (answered_placed l)
  have L := hashes_late l spends (flags := flags) (amount := ctx.amount.toBitVec) (link := link)
  rw [outs] at L
  refine h.agrees_late L (engine_tools l fun _ _ => id) (supplies l rfl) (program_caller l witness)
    (fun many => absurd (l.items.trans (by decide : 1000 ≤ 1001)) (Nat.not_le.mpr (by
      rwa [things_length] at many)))
    (fun on => ?_) (by decide) (by decide) ordered l.selected spent rfl pk some'
    fun _ _ => .of_rest
  exact List.eq_nil_of_length_eq_zero (by rw [things_length, empty on]; rfl)

/-- For every spend in range there is a memory in which NewEngine and Execute accept exactly if
the full Script check does, for a caller that passes no cached hashes. A transaction that spends
an outpoint twice is not valid, and btcd refuses it before it checks a script. -/
theorem late_spend {i : Nat} {input : TxIn} (limits : Spend.TxLimits tx.body)
    (apart : (tx.body.inputs.val.map TxIn.prevout).Nodup)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length)
    (sig : input.scriptSig.code.val.length ≤ 10000)
    (pk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (long : (coins.map (·.output.scriptPubKey.code.val)).flatten.length ≤ 2 ^ 20)
    (few : (tx.inputWitness i).length ≤ 1000)
    (size : (tx.inputWitness i).flatten.length ≤ 2 ^ 40)
    (empty : Taproots flags coin.output.scriptPubKey.code.val → tx.inputWitness i = [])
    (paired : flags.witness = true → flags.p2sh = true) (even : link &&& ~~~1 = link) :
    let ctx : SpendContext := ⟨coins.map Coin.output, i, tx⟩
    AgreesLate permissions (library arena) respond []
      (supplying (spending tx i input coin coins) flags ctx.amount.toBitVec link)
      (spending tx i input coin coins).start root (scriptCheck flags coins i tx) :=
  late_example (c := spending tx i input coin coins) ⟨limits, selected, sig, pk, few, size⟩
    paired even rfl ordered rfl ⟨apart, by rw [spending, List.length_map]; exact ordered, by
      rw [spending, Scene.locks, List.map_map]; exact long⟩ spent rfl rfl empty

end BtcLean.Impl.ISA.RV64.Model
