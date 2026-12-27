import BtcLean.Impl.ISA.RV64.EnginePushInvalid
import BtcLean.Impl.ISA.RV64.EngineSpendAgrees
import BtcLean.Impl.ISA.RV64.LoopRowsLibrary
import BtcLean.Impl.ISA.RV64.ModelIssue
import BtcLean.Impl.ISA.RV64.ModelSpend
import BtcLean.Impl.ISA.RV64.ModelTaproot

/-!
  # NewEngine and Execute on RV64 against the full Script check

  The caller of btcd's script engine calls NewEngine. If the error is nil, it calls Execute on
  the new engine. This file states the result of both calls for a concrete memory that holds
  the linked code, the transaction, its scripts and its witness. Two concrete libraries stand
  for the Go runtime and for the hash and signature functions: `respond` answers NewEngine, and
  `library arena` answers Execute.

  Checked claims:
  * `every_example`: for every input of every transaction in range, every spent output and
    every set of consensus flags, the two calls accept exactly if the Script rule `scriptCheck`
    accepts. This includes Taproot key paths and script paths. The caller gives a source of the
    spent outputs.
  * `every_spend`: the same result, stated for a transaction and its coins. Every spend in range
    has such a memory.
  * In all of these results the caller may give the engine a signature cache from NewSigCache,
    whose Exists and Add also run from the linked code, or nil.
  * `engine_example`: a caller without such a source gets the same result. Here active Taproot
    spends of 32-byte programs are left out, because their signature hash covers all spent
    outputs.
  * The scripts may end inside a push. Both have at most 10,000 bytes, and the witness has at
    most 2,000 items. So a P2WSH script can also start with more items than the stack may hold
    after an opcode. For a Taproot spend each item has at most 10,000 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.Loop (LongSupplies)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (library fetchBase)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

/-- Find an entry of the list of symbols. -/
local macro "find_symbol" l:ident : tactic => `(tactic| (
  delta $l
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

variable {c : Scene} {flags : Script.Flags} {amount link purse object cache : Word}
  {answers : State → State → Prop}

/-- The flag word of the example. A clean stack and a push-only input script are policy rules,
and they are off. -/
theorem flag_bits :
    let word := ((handing cache c flags amount link purse object 15).truncate 32).zeroExtend 64
    word &&& 32 = (0 : Word) ∧ word &&& 1024 = (0 : Word) ∧
      (word &&& 1 = (0 : Word) ↔ flags.p2sh = false) := by
  change (((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32).zeroExtend 64 &&& 32 = _ ∧
    (((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32).zeroExtend 64 &&& 1024 = _ ∧
      ((((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32).zeroExtend 64 &&& 1 = _ ↔ _)
  cases flags
  decide +revert +kernel

/-- The code and the runtime calls for the errors and for a program inside P2SH. The runtime
may give answers besides those for a redeem script. -/
theorem engine_tools (l : c.Fits)
    (weaker : ∀ s t, Rest permissions respond root (handing cache c flags amount link purse object)
      s t → answers s t) :
    EngineTools permissions live calm respond answers c.start
      (handing cache c flags amount link purse object) root 0xc000 (word c.sig.length) c.sig where
  native := native_image l
  refusal := refusal_image l
  push := push_code l
  fetch := fetch_image l
  present := by
    change (0x9000 : Word) ≠ 0
    decide
  answers _ _ few := push_runtime (start_used l) (by omega)
  weaker := weaker
  box := refusal_runtime
  error := push_error l (script_low l).1
  responses := push_responses

/-- A P2SH output has 23 bytes. Another output script of that length does not have the form
that NewEngine tests for. -/
theorem outside_hash (l : c.Fits) (plain : (flags.p2sh && isPayToScriptHash c.pk) = false) :
    OutsideHash permissions live c.start root
      (handing cache c flags amount link purse object) := by
  intro active len
  have size : c.pk.length = 23 := by
    have two := l.pk
    have := congrArg BitVec.toNat (show word c.pk.length = 23 from len)
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have low := (script_low l).2
  rw [size] at low
  have on : flags.p2sh = true := by
    cases off : flags.p2sh
    · exact absurd ((flag_bits (purse := purse) (object := object) (cache := cache)).2.2.mpr
        off) active
    · rfl
  rw [on, Bool.true_and] at plain
  exact ⟨low.held.mono fun _ => given_readable, low.live, low.apart (by decide) (by decide),
    (Verify.P2SH.matches_of_bytes (script_text l).2 size).trans plain⟩

variable {coins : List Coin} {tx : Tx} {coin : Coin} {methods : List Word} {k below call most
  more : Nat} {n rows row method out : Word}

/-- The runtime of the example moves the table of the main stack for a long witness. -/
theorem long_things (l : c.Fits) : LongSupplies permissions (library arena) arena.strict 0x2000 0
    128 (c.things c.items.length).length :=
  Runtime.long_supplies usable (by decide) (by
    rw [things_length]
    exact l.items.trans_lt (by decide))

/-- The heap of the example is large enough for a version-zero program with such a witness. -/
theorem long_budget (l : c.Fits) : witnessBudget arena.strict fee 24000 +
    Loop.longBudget fee 128 (c.things c.items.length).length ≤ rest := by
  have few := l.items
  have cheap : witnessBudget arena.strict fee 24000 + 10000000 + fee ≤ rest := by decide
  rw [things_length]
  unfold Loop.longBudget
  generalize witnessBudget arena.strict fee 24000 = price at cheap ⊢
  generalize fee = turn at cheap ⊢
  generalize rest = most at cheap ⊢
  omega

/-- It is large enough for a tapscript that starts with more than 1,000 items. -/
theorem taproot_long (l : c.Fits) (short : ∀ x ∈ c.items, x.length ≤ 10000) :
    TaprootLong permissions (library arena) arena.strict (c.things c.items.length) fee 0x2000 24000
      rest toll 160 := fun _ => ⟨0, 128, long_things l, by
  rw [things_bytes]
  refine le_trans (Nat.add_le_add_left ?_ _) (taproot_budget short)
  rw [things_length]
  exact Nat.mul_le_mul_right 128 (Nat.mul_le_mul_left 3 l.items)⟩

/-- A spend that needs neither a witness nor a hash: the input of a P2SH output is not push-only,
or a script ends inside a push, or both scripts are empty. The caller can pass any pointer to
cached hashes. -/
theorem early_example (l : c.Fits) (even : link &&& ~~~1 = link) (body : tx.body = c.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    {ctx : SpendContext} (same : ctx = ⟨coins.map Coin.output, c.index, tx⟩)
    (early : ((flags.p2sh && isPayToScriptHash c.pk) = true ∧ isPushOnly c.sig = false) ∨
      ¬Spend.Parses c.sig ∨ ¬Spend.Parses c.pk ∨ c.sig = [] ∧ c.pk = []) :
    Agrees permissions (library arena) respond methods
      (handing cache c flags ctx.amount.toBitVec link purse object) c.start root
      (scriptCheck flags coins c.index tx) := by
  subst same
  set ctx : SpendContext := ⟨coins.map Coin.output, c.index, tx⟩
  obtain ⟨_, index, input, output, items, outs, keeps⟩ := c
  subst body
  set c : Scene := ⟨tx.body, index, input, output, items, outs, keeps⟩ with here
  have selected := l.selected
  have used := start_used l
  have setup := engine_setup l
  have guard : DataAccess permissions.readable (thread + 16) 8 :=
    Low.read (by unfold Low; decide) (by decide)
  have room : (readLE c.start (thread + 16) 8).toNat < (root + 128).toNat := by
    rw [start_guard l]
    decide
  obtain ⟨clean, push, active⟩ :=
    flag_bits (c := c) (flags := flags) (amount := ctx.amount.toBitVec) (link := link)
      (purse := purse) (object := object) (cache := cache)
  obtain ⟨one, two⟩ := script_low l
  obtain ⟨sigText, pkText⟩ := script_text l
  have few (n : Nat) (small : n ≤ 10000) : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have sigFew := l.sig
  by_cases bad : (flags.p2sh && isPayToScriptHash c.pk) = true ∧ isPushOnly c.sig = false
  · -- A P2SH input that is not push-only. The script can end inside a push.
    obtain ⟨on, lock⟩ := Bool.and_eq_true_iff.mp bad.1
    have locking := parse_input two l.pk pkText (Spend.parses_of_scriptHash lock)
    have access : PushOnly.Access permissions (pushStack root) thread 0xc000 c.sig := by
      by_cases left : Spend.Parses c.sig
      · exact (parse_input one l.sig sigText left).pushAccess (parser_image l) (push_image l)
          stack_clear
      · exact (invalid_input one l.sig sigText left).pushAccess (parser_image l) (push_image l)
          stack_clear
    exact (returns_notPushOnly ordered selected spent on setup (entry l flags _ link) clean push
      (fun off => absurd ((active.mp off).symm.trans on) (by decide)) rfl even (objects used).1
      stack_clear (parser_image l) (push_image l)
      ⟨access, (readable_at one).2, one.live, sigText, l.sig.trans_lt (by decide),
        (few _ l.sig).ge, (few _ l.sig).trans_lt (l.sig.trans_lt (by decide))⟩
      (pk ▸ locking) (congrArg (fun k : List UInt8 => word k.length) pk) (pk ▸ lock) bad.2
      (push_error l one)
      push_responses).agrees
  have outside (plain : (flags.p2sh && isPayToScriptHash c.pk) = false) :
      OutsideHash permissions live c.start root
        (handing cache c flags ctx.amount.toBitVec link purse object) :=
    outside_hash l plain
  by_cases left : Spend.Parses c.sig
  swap
  · -- The input script ends inside a push.
    have plain : (flags.p2sh && isPayToScriptHash c.pk) = false := by
      by_contra both
      exact bad ⟨by simpa using both, Bool.eq_false_iff.mpr fun yes =>
        left (Spend.parses_of_isPushOnly yes)⟩
    exact (refuses_cut_input ordered selected spent rfl setup (entry l flags _ link) clean push
      (outside plain) rfl guard room even (objects used) (parser_image l) (error_image l)
      error_responses (invalid_input one l.sig sigText left) l.sig).agrees
  by_cases right : Spend.Parses c.pk
  swap
  · -- The output script ends inside a push.
    exact (refuses_cut_output ordered selected spent pk.symm setup (entry l flags _ link) rfl clean
      push rfl guard room even (objects used) (parser_image l) (error_image l) error_responses
      stack_clear (fun vm pair t via => by
        obtain ⟨rfl, rfl, -⟩ := pair_place used via
        exact object_clear (by decide) (by decide))
      (parse_input one l.sig sigText left) (invalid_input two l.pk pkText right)
      ⟨l.sig, l.pk⟩).agrees
  by_cases empty : c.sig = [] ∧ c.pk = []
  · -- Both scripts are empty.
    have jump := coded l (t := (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline))
      (by find_symbol code)
    have box := coded l (t := (btcdRV64ConvTBase, btcdRV64ConvT)) (by find_symbol code)
    have table := described l (t := (btcdRV64ErrorITabBase, btcdRV64ErrorITab))
      (by find_symbol data)
    have none : c.sig.length = 0 := by rw [empty.1]; rfl
    obtain ⟨s, t, run, at_, -, reply, ret⟩ := returns_empty
      (r := handing cache c flags _ link purse object) (flags := flags) ordered selected spent
      empty.1 (pk.symm.trans empty.2) setup.engine.1
      setup.engine.2.1 setup.engine.2.2.2 jump.1 jump.2.1 jump.2.2.2 setup.write (by decide)
      (none ▸ entry l flags ctx.amount.toBitVec link) (by
        change word c.pk.length = 0
        rw [empty.2]
        rfl) rfl guard room box.1 box.2.2.2 table.1 table.2.2.2
      (stacked (fun _ => readable_high) (by decide) (by decide)) even
      ⟨by decide, stacked (fun _ => readable_high) (by decide) (by decide)⟩ (protect := live)
      setup.engine.2.2.1 table.2.2.1 (interval (by decide) fun _ low _ => .inr (.inr low))
      (box_runtime fun _ => live_calm)
    exact Leads.rejected run at_ reply ret
  exact absurd early (by simp only [bad, left, right, empty, not_true, or_self, not_false_eq_true])

/-- NewEngine and Execute on the example, for a caller with or without a source of spent
outputs. The relation `answers` holds the answers of the runtime after the allocations. -/
theorem asked_example (l : c.Fits) (paired : flags.witness = true → flags.p2sh = true)
    (even : link &&& ~~~1 = link) (body : tx.body = c.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness c.index = c.items)
    {ctx : SpendContext} (same : ctx = ⟨coins.map Coin.output, c.index, tx⟩)
    (place : Placed c (passing c flags ctx.amount.toBitVec link purse object) answers k)
    (few : k ≤ 6081 + 2 ^ 15)
    (weaker : ∀ s t, answered c flags ctx.amount.toBitVec link purse object s t → answers s t)
    (given_ : Supplied permissions live respond answers root c.start
      (passing c flags ctx.amount.toBitVec link purse object) n rows row method out)
    (tap : Taproots flags c.pk → purse ≠ 0 ∧ TaprootCaller permissions (library arena) live given
      respond arena.strict (seat 0x3000) (10000 * fee + rest) c.start
      (passing c flags ctx.amount.toBitVec link purse object) root 0xc000 (word c.sig.length)
      (word c.sig.length) n row method out ctx (c.things c.items.length) 32 inner fee 0x2000 24000
      rest below call most more ∧ TaprootLong permissions (library arena) arena.strict
        (c.things c.items.length) fee 0x2000 24000 rest call more)
    (leads : ∀ s t, answers s t → Leads permissions respond methods s t) :
    Agrees permissions (library arena) respond methods
      (passing c flags ctx.amount.toBitVec link purse object) c.start root
      (scriptCheck flags coins c.index tx) := by
  by_cases early : ((flags.p2sh && isPayToScriptHash c.pk) = true ∧ isPushOnly c.sig = false) ∨
      ¬Spend.Parses c.sig ∨ ¬Spend.Parses c.pk ∨ c.sig = [] ∧ c.pk = []
  · exact early_example l even body ordered spent pk same early
  push Not at early
  obtain ⟨-, left, right, empty⟩ := early
  subst same
  set ctx : SpendContext := ⟨coins.map Coin.output, c.index, tx⟩
  obtain ⟨_, index, input, output, items, outs, keeps⟩ := c
  subst body
  set c : Scene := ⟨tx.body, index, input, output, items, outs, keeps⟩ with here
  have selected := l.selected
  -- Both scripts are complete, and one is not empty.
  have h := caller (ctx := ctx) (amount := ctx.amount.toBitVec) (purse := purse)
    (object := object) (n := 10000 * fee + rest) (depth := 0x3000) (k := k) l left right paired
    even rfl rfl witness (by decide) (by omega)
    ((show _ ≤ 8 * (7 * 2 ^ 40 - 2 ^ 23 - (6081 + 2 ^ 15)) by decide).trans (by omega)) place
  exact h.agrees (engine_tools l weaker) (supplies l rfl) (program_caller l witness)
    (fun _ _ => ⟨0, 128, long_things l, long_budget l⟩)
    (hash_caller (ctx := ctx) l rfl)
    (by decide) (by decide) ordered selected spent rfl pk empty given_ tap leads

/-- NewEngine and Execute on the example, against the full Script check. The caller gives no
source of spent outputs. -/
theorem engine_example (l : c.Fits) (paired : flags.witness = true → flags.p2sh = true)
    (even : link &&& ~~~1 = link) (body : tx.body = c.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness c.index = c.items)
    (old' : flags.witness = true → ∀ program, witnessProgram? c.pk = some (1, program) →
      program.length = 32 → flags.taproot = false) :
    let ctx : SpendContext := ⟨coins.map Coin.output, c.index, tx⟩
    Agrees permissions (library arena) respond [] (asking c flags ctx.amount.toBitVec link) c.start
      root (scriptCheck flags coins c.index tx) :=
  asked_example l paired even body ordered spent pk witness rfl (answered_placed l) (by decide)
    (fun _ _ => id) (n := 0) (rows := 0) (row := 0) (method := 0) (out := 0) (.inl rfl)
    (below := 0) (call := 0) (most := 0) (more := 0)
    (fun ⟨on, active, key, found, size⟩ =>
      absurd ((old' on key found size).symm.trans active) (by decide))
    fun _ _ => .of_rest

/-- NewEngine and Execute on the example, against the full Script check, for every spend. The
caller gives a source of spent outputs. -/
theorem every_example (l : c.Fits) (paired : flags.witness = true → flags.p2sh = true)
    (even : link &&& ~~~1 = link) (body : tx.body = c.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (outs : c.outs = coins.map Coin.output)
    (spent : coins[c.index]? = some coin) (pk : c.pk = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness c.index = c.items)
    (short : Taproots flags c.pk → ∀ x ∈ c.items, x.length ≤ 10000) :
    let ctx : SpendContext := ⟨coins.map Coin.output, c.index, tx⟩
    Agrees permissions (library arena) respond [fetchBase]
      (fetching c flags ctx.amount.toBitVec link) c.start root
      (scriptCheck flags coins c.index tx) := by
  have paid : c.outs[c.index]? = some coin.output := by simp [outs, spent]
  have many : c.outs.length = c.body.inputs.val.length := by
    rw [outs, List.length_map, ordered, body]
  exact asked_example l paired even body ordered spent pk witness rfl (sourcing_placed l) le_rfl
    (fun _ _ => .inl) (.inr ⟨source_given l, fun _ _ => .inr⟩)
    (fun on => ⟨by decide, taproot_caller l rfl outs.symm paid pk many (short on) (by decide)
      (by decide), taproot_long l (short on)⟩)
    fun _ _ given_ => given_.elim .of_rest (.of_sourced (by decide))

/-- The scene for input `i` of the transaction `tx`, which spends the output of `coin`. The
transaction spends `coins`. The caller gives the engine a signature cache if `keeps` holds. -/
def spending (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (coins : List Coin)
    (keeps : Bool := false) : Scene :=
  ⟨tx.body, i, input, coin.output.scriptPubKey.code.val, tx.inputWitness i,
    coins.map Coin.output, keeps⟩

/-- For every spend in range there is a memory in which NewEngine and Execute accept exactly if
the full Script check does. The caller gives the engine a signature cache if `keeps` holds, and
nil otherwise. -/
theorem every_spend {i : Nat} {input : TxIn} (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length)
    (sig : input.scriptSig.code.val.length ≤ 10000)
    (pk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (few : (tx.inputWitness i).length ≤ 2000)
    (size : (tx.inputWitness i).flatten.length ≤ 2 ^ 40)
    (short : Taproots flags coin.output.scriptPubKey.code.val →
      ∀ x ∈ tx.inputWitness i, x.length ≤ 10000)
    (paired : flags.witness = true → flags.p2sh = true) (even : link &&& ~~~1 = link)
    (keeps : Bool := false) :
    let ctx : SpendContext := ⟨coins.map Coin.output, i, tx⟩
    Agrees permissions (library arena) respond [fetchBase]
      (fetching (spending tx i input coin coins keeps) flags ctx.amount.toBitVec link)
      (spending tx i input coin coins keeps).start root (scriptCheck flags coins i tx) :=
  every_example (c := spending tx i input coin coins keeps) ⟨limits, selected, sig, pk, few, size⟩
    paired even rfl ordered rfl spent rfl rfl short

end BtcLean.Impl.ISA.RV64.Model
