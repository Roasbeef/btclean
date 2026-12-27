import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.CheckSite
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Rule
import BtcLean.Impl.ISA.RV64.Chain.Connect.LiteralLast
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunRefused
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite

/-!
# The check of the inputs in the loop of `ConnectBlock`

Checked claims:

* `runInputs`: the function calls `CheckTxInputs` and adds the fee to the sum. It goes on exactly
  when the transaction is valid and the sum is in range.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext loopFee)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a b : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' : List (Word × Nat)}
  {coins : UtxoSet} {o : RunOwn} {spent len i fees cost total : Nat} {txs : List Tx} {tx : Tx}
  {e : Word × BlockHeader} {rest : Branch} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The check of the inputs of a transaction that is not a coinbase. -/
theorem runInputs (checks : ChecksInputs V lib m) (site : RunSite p lib r C txs e rest b m)
    (fit : TxFit tx) (plain : ¬tx.Coinbase) (object : TxAt p a tx heap)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + checkRoom V tx ≤ total)
    (under : fees ≤ Consensus.maxMoney)
    (now : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1856#64, u, heap⟩ fun t =>
      RunRefused V lib cell r C K F m total t ∧ (∀ spends, tx.inputCoins? coins = some spends →
          tx.InputsValid coins C.height → ¬fees + loopFee spends tx ≤ Consensus.maxMoney) ∨
        ∃ spends F'', tx.inputCoins? coins = some spends ∧ tx.InputsValid coins C.height ∧
          fees + loopFee spends tx ≤ Consensus.maxMoney ∧
            t.pc = coreRV64ConnectBlockBase + 2052#64 ∧ t.regs 16 = r 2 - 4208#64 ∧
              EmptyState p H (txState r) t.mem ∧
              RunState V lib cell r C K F m a i cost (fees + loopFee spends tx) coins
                (spent + checkRoom V tx) F'' o len t.regs t.mem := by
  have stack := site.stack
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  have above := (site.branch.frozen now.memory.over.same).1
  have height := above.height
  rw [← site.tip, ← site.tall] at height
  obtain ⟨shown, fixed⟩ : Given p 8 (r 13, 28) := by rw [site.tip]; exact above.links
  have feePlace := now.saved.fee
  have low := site.low
  have tall := site.tall
  rv_run code'
  rw [sext_word (n := C.height) (by omega)]
  refine leads_pause (known := fun mid =>
    Changes [(r 2 - 2848#64, 8), (r 2 - 496#64, 72)] heap mid ∧ TxAt p a tx mid ∧
      readLE mid (r 2 - 496#64) 8 = 0#64 ∧
      readLE mid (r 2 - 496#64 + 8#64) 8 = r 2 - 496#64 + 24#64 ∧
      readLE mid (r 2 - 496#64 + 40#64) 8 = r 2 - 496#64 + 56#64 ∧
      readLE mid (r 2 - 496#64 + 16#64) 8 = 0#64 ∧ readLE mid (r 2 - 496#64 + 48#64) 8 = 0#64)
    ⟨by region, object, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  clear object code' height shown fixed feePlace
  rintro mid ⟨stores, object, word, reason, message, first, second⟩
  have hashShown : Shown p.readable 1 (a + 57#64, 32) := by
    have := object.object.shown
    region
  have still := changes_frozen (p := p) stores (by simpa using ⟨by region, by region⟩)
  replace now := now.stores (w := u) stores still (by
    rv_each ⟨scratch_locals (by region), scratch_objects (by region)⟩) fun _ _ => rfl
  have mine : H.Owned mid (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
  have state : EmptyState p H (r 2 - 496#64) mid :=
    .built (by region) (taken_part mine (by region)) word reason message first second
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 2002#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = a := by subst regs'; rv_fact
  have w11 : w 11 = r 2 - 496#64 := by subst regs'; rv_fact
  have w12 : w 12 = r 14 := by subst regs'; rv_fact
  have w13 : w 13 = BitVec.ofNat 64 C.height := by subst regs'; rv_fact
  have w14 : w 14 = r 2 - 2848#64 := by subst regs'; rv_fact
  have regs : RunRegs r a i w := by
    subst regs'
    exact now.regs.after (by rv_keeps)
  replace now := now.turn regs
  have away {x : Word} {n : Nat} (part : Part (x, n) (r 2 - 1051696#64, 1051696)) :
      ∀ f ∈ F', Apart f (x, n) := fun f mem =>
    (now.memory.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right part
  have w22 : w 22 = r 2 - 456#64 := by subst regs'; rv_fact
  have w23 : w 23 = r 2 - 488#64 := by subst regs'; rv_fact
  clear regs' word reason message first second stores above kept u2 u8 u9 u21 u24 u26
  obtain ⟨k, room⟩ := now.memory.over.room all few
  have same := now.memory.over.same
  have call : CheckSite V w tx coins C.height F' mid := by
    refine ⟨⟨by rw [w1]; decide, ?_, ?_, ?_, ?_, site.inverses.frozen same, site.money.frozen same,
      ?_, w13, by omega, ?_, plain, fit.outputs, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [w2, w10, w11, w12, w14]
    · region
    · exact taken_part mine (by region)
    · exact away (by region)
    · exact object
    · exact now.memory.over.view
    · have := fit.many
      unfold largeLimit at this
      omega
    · exact ⟨k + refuseRoom, by rwa [Nat.add_assoc, Nat.add_comm refuseRoom]⟩
    · region
    · exact taken_part mine (by region)
    · exact away (by region)
    · region
    · exact state
    · exact away (by region)
    · region
    · region
  refine leads_handed (checks same call) now.saved.host.keep ?_
  rintro q out top saved - ⟨step, F'', grown, view, verdict⟩ still
  rw [w12] at step view
  rw [w11, w14] at verdict
  have parts : ∀ z ∈ checkRanges w, ∃ y ∈ connectScratch r, Part z y := by
    simp only [checkRanges, w2, w11, w14]
    rv_each ⟨scratch_calls (by region), scratch_locals (by region), scratch_objects (by region)⟩
  have owned : ∀ g ∈ o.ranges ++ connectStack r :: K.ranges, H.Owned mid g.1 g.2 := fun g mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact now.memory.mine g mem
    · exact now.memory.over.mine g mem
  have before := now.memory.over.step.used
  have q22 := (saved 22 (by decide)).trans w22
  have q23 := (saved 23 (by decide)).trans w23
  replace now := now.call step still grown view parts (kept_call top saved)
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  rw [w1]
  rcases verdict with ⟨yes, valid, state, fee⟩ | ⟨no, invalid, refused⟩
  · obtain ⟨spends, found, value, bound⟩ := fee_found valid plain
    rw [value] at fee
    obtain ⟨index, total', sum⟩ := id now.numbers
    obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
    obtain ⟨moneyShown, moneyFixed, money⟩ := (site.money.frozen now.memory.over.same).read
    rv_run code'
    rv_run code'
    have max : Consensus.maxMoney = 2100000000000000 := by decide
    have added : BitVec.ofNat 64 (loopFee spends tx) + BitVec.ofNat 64 fees =
        BitVec.ofNat 64 (fees + loopFee spends tx) := by rw [BitVec.add_comm, ← BitVec.ofNat_add]
    rw [added, toNat_small (a := fees + loopFee spends tx) (by omega),
      toNat_small (a := Consensus.maxMoney) (by omega)]
    refine leads_pause (known := fun next => Changes [(r 2 - 3104#64, 8), (r 2 - 3072#64, 8),
      (r 2 - 2992#64, 8)] out next ∧ RunNumbers r i cost (fees + loopFee spends tx) next)
        ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
    rintro next ⟨stores, numbers⟩
    have still := changes_frozen (p := p) stores (by rv_each ⟨by region, by region, by region⟩)
    have copy : Copy out next (r 2 - 496#64) (r 2 - 496#64) 72 := changes_copy stores (by
      rv_each ⟨by region, by region, by region⟩)
    refine name_regs fun w' regs' => ?_
    have regs : RunRegs r a i w' := by
      subst regs'
      exact now.regs.after (by rv_keeps)
    have w16 : w' 16 = r 2 - 4208#64 := by subst regs'; rv_fact
    replace now := now.count stores still regs numbers
    have mine : H.Owned next (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
    replace state := state.copied copy (taken_part mine (by region))
    clear regs'
    refine leads_branch (fun yes => ?_) fun no => ?_
    · exact .done (.inr ⟨spends, F'', found, valid, yes, rfl, w16, state, now⟩)
    · have code' := connectChecks_loaded (now.saved.code .connectBlock)
      rv_run code'
      refine .done (.inl ⟨⟨.fees, rfl, a, i, cost, _, coins, _, F'', o, len, few, now, state,
        by rv_fact⟩,
        fun other found' _ => ?_⟩)
      obtain rfl := Option.some.inj (found.symm.trans found')
      exact no
  · rv_run code'
    rv_run code'
    exact .done (.inl ⟨⟨.inputs, rfl, a, i, cost, fees, coins, _, F'', o, len, few, now, ⟨mid,
      F'', refused, fun g mem => (List.mem_append.mp mem).imp_right (owned g), before⟩,
      by rv_fact, by rv_fact, by
        refine (congrArg (fun z => Shown p.readable 1 (z + 57#64, 32)) (?_ : _ = a)).mpr hashShown
        exact (saved 8 (by decide)).trans regs.u8⟩,
      fun _ _ valid => absurd valid invalid⟩)

end BtcLean.Impl.ISA.RV64.Chain
