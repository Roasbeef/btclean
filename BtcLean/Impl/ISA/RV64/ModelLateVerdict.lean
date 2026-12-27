import BtcLean.Impl.ISA.RV64.EngineLateAgrees
import BtcLean.Impl.ISA.RV64.ModelLate
import BtcLean.Impl.ISA.RV64.ModelVerdict

/-!
  # A caller with or without cached hashes in the example, against the full Script check on RV64

  btcd's block validation passes the cached signature hashes of a transaction
  with witness data, and it passes nil for every other transaction. This file
  states the result of NewEngine and Execute for both callers and a concrete
  memory. Each caller gives NewEngine a fetcher for the spent outputs. The Go
  runtime, the fetcher and the hash and signature functions are two concrete
  libraries: `respond` answers NewEngine until it computes hashes, and
  `library arena` answers all later calls.

  Checked claims:
  * `late_example`: if the caller passes nil, then the two calls accept exactly
    if the Script rule `scriptCheck` accepts.
  * `late_spend`: every spend in range has such a memory. The inputs of the
    transaction spend different outpoints, and the scripts of the spent outputs
    have at most 1 MiB together. For a spend of an active Taproot output with a
    witness, the outpoint of the signed input is not the null outpoint.
  * `hashing_example` and `hashing_spend`: one statement for both callers. It
    meets the premises of `EngineCaller.agrees_hashing` in both cases.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (library fetchBase)
open BtcLean.Impl.ISA.SigHashes (NullPoint)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

variable {c : Scene} {flags : Script.Flags} {link : Word} {coins : List Coin} {tx : Tx}
  {coin : Coin} {methods : List Word}

/-- NewEngine and Execute on the example, against the full Script check. The caller passes no
cached hashes, and it gives a fetcher for all spent outputs. -/
theorem late_example (l : c.Fits) (paired : flags.witness = true → flags.p2sh = true)
    (even : link &&& ~~~1 = link) (body : tx.body = c.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (outs : c.outs = coins.map Coin.output) (spends : c.Spends)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness c.index = c.items)
    (short : Taproots flags c.pk → ∀ x ∈ c.items, x.length ≤ 10000)
    (regular : Taproots flags c.pk → c.items ≠ [] → ¬NullPoint c.input.prevout) :
    let ctx : SpendContext := ⟨coins.map Coin.output, c.index, tx⟩
    AgreesLate permissions (library arena) respond methods
      (supplying c flags ctx.amount.toBitVec link) c.start root
      (scriptCheck flags coins c.index tx) := by
  intro ctx
  by_cases early : ((flags.p2sh && isPayToScriptHash c.pk) = true ∧ isPushOnly c.sig = false) ∨
      ¬Spend.Parses c.sig ∨ ¬Spend.Parses c.pk ∨ c.sig = [] ∧ c.pk = []
  · exact (early_example l even body ordered spent pk rfl early).late
  push Not at early
  obtain ⟨-, left, right, some'⟩ := early
  obtain ⟨_, index, input, output, items, all, keeps⟩ := c
  subst body
  set c : Scene := ⟨tx.body, index, input, output, items, all, keeps⟩ with here
  have h := caller (ctx := ctx) (amount := ctx.amount.toBitVec) (purse := Scene.ledger)
    (object := Scene.finder) (cache := 0) (n := 10000 * fee + rest) (depth := 0x3000) (k := 6081)
    l left right paired even rfl rfl witness (by decide) (by decide) (by decide)
    (answered_placed l)
  have L := hashes_late l spends (flags := flags) (amount := ctx.amount.toBitVec) (link := link)
  rw [outs] at L
  refine h.agrees_hashing (engine_tools l fun _ _ => id) (supplies l rfl) (program_caller l witness)
    (fun _ _ => ⟨0, 128, long_things l, long_budget l⟩)
    (fun _ _ _ => .inr ⟨_, _, _, _, _, L, fun on some' => ⟨_, _, _, _,
      { taproot_checks l (short on) with
        regular := fun input' at_ => ?_ }, taproot_long l (short on)⟩⟩)
    (by decide) (by decide) ordered l.selected spent rfl pk some' fun _ _ => .of_rest
  obtain rfl := Option.some.inj (l.selected.symm.trans at_)
  exact regular on fun nil =>
    some' (List.eq_nil_of_length_eq_zero (by rw [things_length, nil]; rfl))

/-- For every spend in range there is a memory in which NewEngine and Execute accept exactly if
the full Script check does, for a caller that passes no cached hashes. A transaction that spends
an outpoint twice is not valid, and btcd refuses it before it checks a script. The caller gives
the engine a signature cache if `keeps` holds, and nil otherwise. -/
theorem late_spend {i : Nat} {input : TxIn} (limits : Spend.TxLimits tx.body)
    (apart : (tx.body.inputs.val.map TxIn.prevout).Nodup)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length)
    (sig : input.scriptSig.code.val.length ≤ 10000)
    (pk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (long : (coins.map (·.output.scriptPubKey.code.val)).flatten.length ≤ 2 ^ 20)
    (few : (tx.inputWitness i).length ≤ 2000)
    (size : (tx.inputWitness i).flatten.length ≤ 2 ^ 40)
    (short : Taproots flags coin.output.scriptPubKey.code.val →
      ∀ x ∈ tx.inputWitness i, x.length ≤ 10000)
    (regular : Taproots flags coin.output.scriptPubKey.code.val → tx.inputWitness i ≠ [] →
      ¬NullPoint input.prevout)
    (paired : flags.witness = true → flags.p2sh = true) (even : link &&& ~~~1 = link)
    (keeps : Bool := false) :
    let ctx : SpendContext := ⟨coins.map Coin.output, i, tx⟩
    AgreesLate permissions (library arena) respond methods
      (supplying (spending tx i input coin coins keeps) flags ctx.amount.toBitVec link)
      (spending tx i input coin coins keeps).start root (scriptCheck flags coins i tx) :=
  late_example (c := spending tx i input coin coins keeps) ⟨limits, selected, sig, pk, few, size⟩
    paired even rfl ordered rfl ⟨apart, by rw [spending, List.length_map]; exact ordered, by
      rw [spending, Scene.locks, List.map_map]; exact long⟩ spent rfl rfl short regular

/-- The registers of a caller that passes the cached hashes if `cached` holds, and nil otherwise.
In both cases it gives a source of the spent outputs. -/
def calling (cached : Bool) (c : Scene) (flags : Script.Flags) (amount link : Word) : Nat → Word :=
  bif cached then fetching c flags amount link else supplying c flags amount link

/-- NewEngine and Execute on the example, against the full Script check. The caller passes the
cached hashes or nil. -/
theorem hashing_example (cached : Bool) (l : c.Fits)
    (paired : flags.witness = true → flags.p2sh = true) (even : link &&& ~~~1 = link)
    (body : tx.body = c.body) (ordered : coins.length = tx.body.inputs.val.length)
    (outs : c.outs = coins.map Coin.output) (spent : coins[c.index]? = some coin)
    (pk : c.pk = coin.output.scriptPubKey.code.val) (witness : tx.inputWitness c.index = c.items)
    (short : Taproots flags c.pk → ∀ x ∈ c.items, x.length ≤ 10000)
    (late : cached = false → c.Spends ∧
      (Taproots flags c.pk → c.items ≠ [] → ¬NullPoint c.input.prevout)) :
    let ctx : SpendContext := ⟨coins.map Coin.output, c.index, tx⟩
    AgreesLate permissions (library arena) respond [fetchBase]
      (calling cached c flags ctx.amount.toBitVec link) c.start root
      (scriptCheck flags coins c.index tx) := by
  intro ctx
  cases cached with
  | false =>
    obtain ⟨spends, regular⟩ := late rfl
    exact late_example l paired even body ordered outs spends spent pk witness short regular
  | true =>
  by_cases early : ((flags.p2sh && isPayToScriptHash c.pk) = true ∧ isPushOnly c.sig = false) ∨
      ¬Spend.Parses c.sig ∨ ¬Spend.Parses c.pk ∨ c.sig = [] ∧ c.pk = []
  · exact (early_example l even body ordered spent pk rfl early).late
  push Not at early
  obtain ⟨-, left, right, some'⟩ := early
  have paid : c.outs[c.index]? = some coin.output := by simp [outs, spent]
  have many : c.outs.length = c.body.inputs.val.length := by
    rw [outs, List.length_map, ordered, body]
  obtain ⟨_, index, input, output, items, all, keeps⟩ := c
  subst body
  set c : Scene := ⟨tx.body, index, input, output, items, all, keeps⟩ with here
  have h := caller (ctx := ctx) (amount := ctx.amount.toBitVec) (purse := Scene.purse)
    (object := Scene.record) (n := 10000 * fee + rest) (depth := 0x3000) (k := 6081 + 2 ^ 15) l left
    right paired even rfl rfl witness (by decide) (by decide) (by decide) (sourcing_placed l)
  have given_ : Scene.purse ≠ 0 := by decide
  exact h.agrees_hashing (engine_tools l fun _ _ => .inl) (supplies l rfl)
    (program_caller l witness) (fun _ _ => ⟨0, 128, long_things l, long_budget l⟩)
    (fun _ _ _ => .inl ⟨_, _, _, _, _, hash_caller (ctx := ctx) l rfl,
      .inr ⟨source_given l, fun _ _ => .inr⟩, fun on => ⟨given_, _, _, _, _,
        taproot_caller l rfl outs.symm paid pk many (short on) (by decide) (by decide),
        taproot_long l (short on)⟩⟩)
    (by decide) (by decide) ordered l.selected spent rfl pk some'
    fun _ _ reply => reply.elim .of_rest (.of_sourced (by decide))

/-- For every spend in range there is a memory in which NewEngine and Execute accept exactly if
the full Script check does. The caller passes the cached hashes if `cached` holds, and nil
otherwise. In the same way `keeps` says whether it passes a signature cache. Only a caller that
passes no hashes has the premises `late` about the other inputs and about the outpoint of the
signed input. -/
theorem hashing_spend (cached : Bool) {i : Nat} {input : TxIn} (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length)
    (sig : input.scriptSig.code.val.length ≤ 10000)
    (pk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (few : (tx.inputWitness i).length ≤ 2000)
    (size : (tx.inputWitness i).flatten.length ≤ 2 ^ 40)
    (short : Taproots flags coin.output.scriptPubKey.code.val →
      ∀ x ∈ tx.inputWitness i, x.length ≤ 10000)
    (late : cached = false → (tx.body.inputs.val.map TxIn.prevout).Nodup ∧
      (coins.map (·.output.scriptPubKey.code.val)).flatten.length ≤ 2 ^ 20 ∧
        (Taproots flags coin.output.scriptPubKey.code.val → tx.inputWitness i ≠ [] →
          ¬NullPoint input.prevout))
    (paired : flags.witness = true → flags.p2sh = true) (even : link &&& ~~~1 = link)
    (keeps : Bool := false) :
    let ctx : SpendContext := ⟨coins.map Coin.output, i, tx⟩
    AgreesLate permissions (library arena) respond [fetchBase]
      (calling cached (spending tx i input coin coins keeps) flags ctx.amount.toBitVec link)
      (spending tx i input coin coins keeps).start root (scriptCheck flags coins i tx) :=
  hashing_example cached (c := spending tx i input coin coins keeps)
    ⟨limits, selected, sig, pk, few, size⟩ paired even rfl ordered rfl spent rfl rfl short
    fun no => ⟨⟨(late no).1, by rw [spending, List.length_map]; exact ordered, by
      rw [spending, Scene.locks, List.map_map]; exact (late no).2.1⟩, (late no).2.2⟩

end BtcLean.Impl.ISA.RV64.Model
