import BtcLean.Impl.ISA.BlockRules.JoinUnique
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEnd
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinAmount
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinForks
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinInputs
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinRules
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinSetup

/-!
  # The checks of btcd's checkConnectBlock over its view on RV64

  UNFINISHED: this file does not build and no module imports it from `BtcLean.lean`, because
  it joins the parts as the old binary had them. HANDOFF.md says how the new parts fit.

  Checked claims:
  * `leads_joinBody`: the function checks a block against the coins in its view. It returns no
    error exactly if all checks pass. Then the view has the coins behind the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {u : Nat → Word}
  {start m₁ heap : Memory} {ws hs₀ ds₀ hs ds ks new : List (Word × Nat)} {cost depth k n : Nat}
  {p : Word} {bs : List Word} {b : BtcLean.Block} {l : List BlockHeader} {P : ChainParams}
  {last : Option Nat} {active : Word → List BlockHeader → Prop}
  {seen : List BlockHeader → Prop} [Decidable (active 2#64 l)] [Decidable (active 3#64 l)]
  [Decidable (active 4#64 l)]
  {claim : (Nat → Word) → Memory → Prop} {t : CoinTable} {q : Nat → Word}
  {deep : Nat} {price : BtcLean.Block → Nat}

/-- The function accepts the block over the view `t`, and `t'` is the view behind the block. -/
def JoinAccepts (P : ChainParams) (last : Option Nat) (hashes : Prop)
    (active : Word → List BlockHeader → Prop) (l : List BlockHeader) (b : BtcLean.Block)
    [Decidable hashes] [Decidable (active 2#64 l)] [Decidable (active 3#64 l)]
    [Decidable (active 4#64 l)] (t t' : CoinTable) : Prop :=
  t.JoinsBlock P.subsidyHalvingInterval (blockFlags P hashes active b.header l) (active 2#64 l)
    (fun t' => AboveCheckpoint last l.length →
      t'.ScriptsPass (blockFlags P hashes active b.header l) b.txs.val) l b.txs.val t'

/-- A condition that holds counts like the true one. -/
theorem CoinTable.lockOf_true {on : Prop} [Decidable on] (yes : on) {tx : Tx} :
    t.lockOf on l tx = t.lockOf True l tx := by
  unfold CoinTable.lockOf
  rw [decide_eq_true yes, decide_eq_true trivial]

/-- The flags on the stack count for equal conditions. -/
theorem JoinSetup.congr {m : Memory} {d : Word} {len : Nat} {p2sh p2sh' segwit segwit' : Prop}
    [Decidable p2sh] [Decidable p2sh'] [Decidable segwit] [Decidable segwit']
    (h : JoinSetup u d len p2sh segwit m) (one : p2sh ↔ p2sh') (two : segwit ↔ segwit') :
    JoinSetup u d len p2sh' segwit' m where
  data := h.data
  size := h.size
  hashes := h.hashes.trans (if_congr one rfl rfl)
  witness := h.witness.trans (if_congr two rfl rfl)
  state := h.state.trans two

/-- So do the flags in the registers. -/
theorem JoinCostRegs.congr {d : Word} {len j sum : Nat} {p2sh p2sh' segwit segwit' : Prop}
    [Decidable p2sh] [Decidable p2sh'] [Decidable segwit] [Decidable segwit']
    (h : JoinCostRegs G u d len j sum p2sh segwit q) (one : p2sh ↔ p2sh')
    (two : segwit ↔ segwit') : JoinCostRegs G u d len j sum p2sh' segwit' q :=
  { h with
    hashes := h.hashes.trans (if_congr one rfl rfl)
    witness := h.witness.trans (if_congr two rfl rfl) }

/-- The checks behind the loops over the coins take at most this much from the heap. -/
def joinRest (G : Program) (D : DeploymentView) (price : BtcLean.Block → Nat)
    (b : BtcLean.Block) : Nat :=
  D.cost + (3 * G.fee + 176) + ((b.txs.val.map (lockCost G D)).sum +
    (4 * G.fee + (D.cost + price b)))

/-- All checks take at most this much. The view has at most `n` keys. -/
def joinBodyCost (G : Program) (V : CoinMapView) (D : DeploymentView)
    (price : BtcLean.Block → Nat) (b : BtcLean.Block) (n : Nat) : Nat :=
  D.cost + ((b.txs.val.map (sigCost G)).sum +
    (joinInputsCost G V b.txs.val n + joinRest G D price b))

set_option maxRecDepth 65536 in
/-- The function checks the block over the view `t`. -/
theorem leads_joinBody {hashes : Prop} [Decidable hashes]
    (hashes_ : hashes ↔ ScriptHashOn b.header) (lib : CoinRuntime G V) (sort : SortLibrary G)
    (gl : SequenceInputs G S) (states : DeploymentStates G S D (u 10) seen active) (here : seen l)
    (scripts_ : ScriptStates G S V D (u 10) deep price) (site : BtcdConnectArgs G S u l b P last bs)
    (deep₁ : D.deep + 224 ≤ depth) (deep₂ : G.deep + 872 ≤ depth) (deep₃ : deep ≤ depth)
    (cheap : joinBodyCost G V D price b n ≤ k)
    (order : active 3#64 l → hashes) (order' : active 4#64 l → active 3#64 l)
    (below : t.Below l.length) (short : ∀ tx ∈ b.txs.val, ShortSpends t tx)
    (state : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs b.txs.val hs₀
      ds₀ hs ds ks t n m₁ heap) (kept : JoinKept u p heap)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread)
    (bad : ∀ q last_, RuleError G D start ds₀ ks m₁ q last_ →
      (¬∃ t', JoinAccepts P last hashes active l b t t') → claim q last_)
    (done : ∀ q last_ t',
      JoinDone G S V D start (u 13) p bs b.txs.val hs₀ ds₀ ks t' b.header.hash m₁ q last_ →
      JoinAccepts P last hashes active l b t t' → claim q last_) :
    Leads G.p G.lib ⟨0x2fc1a8#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  delta joinBodyCost joinRest at cheap
  have gl' := gl.coins
  refine leads_joinSetup (on := hashes) hashes_ lib states here site (by omega) (by omega)
    (by omega)
    state kept top thread fun q₁ heap₁ hs₁ ds₁ state₁ kept₁ setup₁ regs₁ => ?_
  clear state kept top thread
  -- the errors of the loops before the deployments change again
  have error {q' : Nat → Word} {last_ : Memory}
      (h : JoinError G start (ds₁ ++ ks) heap₁ q' last_) : RuleError G D start ds₀ ks m₁ q' last_ :=
    h.rules states state₁.holds state₁.kept state₁.same (state₁.others.fresh start)
  have hash_ : hashes ↔ (blockFlags P hashes active b.header l).p2sh = true := by
    simp [blockFlags, joinFlags]
  have seg_ : active 3#64 l ↔ (blockFlags P hashes active b.header l).witness = true := by
    simp [blockFlags, joinFlags]
  refine leads_joinCosts (flags := blockFlags P hashes active b.header l)
    (rest := joinInputsCost G V b.txs.val n + joinRest G D price b) lib gl' deep₂
    (by delta joinRest; omega) site.frame site.args site.view site.away site.link site.thread
    site.box.txs site.list site.at_bs short b.txs.val.length 0 0 _ q₁ heap₁ new hs₁
    (Nat.zero_add _) (Nat.zero_le _) (by delta joinRest; rw [List.drop_zero]; omega) state₁.join
    kept₁ (setup₁.congr hash_ seg_) (regs₁.congr hash_ seg_)
    (fun q' last_ h no => bad q' last_ (error h) fun ⟨_, yes⟩ => no yes.costs)
    fun q₂ heap₂ new₂ hs₂ k₂ costs cheap₂ state₂ kept₂ setup₂ top₂ thread₂ at6 at11 => ?_
  clear regs₁ kept₁ setup₁
  rw [List.drop_zero] at costs
  replace setup₂ := setup₂.congr hash_.symm seg_.symm
  have connect := state₂.code.1.2
  have still := state₂.now.world.still
  go_run 0x2ee
  refine leads_joinInputs (rest := joinRest G D price b) lib gl' deep₂ (by delta joinRest; omega)
    site.frame site.args site.view site.away site.link site.thread site.chain site.field
    site.field' site.old site.box.txs site.list site.at_bs b.txs.val.length 0 0 k₂ n _ heap₂ new₂
    hs₂ t (Nat.zero_add _) (by decide) (by rw [List.drop_zero]; exact cheap₂) state₂ kept₂ setup₂
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (fun q' last_ h no => bad q' last_ (error h) fun ⟨_, yes⟩ =>
      no (yes.joins.elim fun fees one => ⟨_, fees, one.1⟩))
    fun q₃ heap₃ new₃ hs₃ k₃ n₃ t₃ fees joins fits cheap₃ state₃ kept₃ setup₃ top₃ thread₃ at7 at8
      at11' => ?_
  case refine_8 =>
    rw [List.drop_zero] at joins
    have known := (CoinTable.joins_known joins below).1
    refine leads_joinAmount (P := P) lib gl' (by omega) (by delta joinRest at cheap₃; omega)
      site.frame site.args site.away site.link site.thread site.chain site.field site.field'
      site.rules site.box.txs site.list site.some state₃ kept₃ fits top₃ thread₃ at7 at8 at11'
      (fun q' last_ h no => bad q' last_ (error h) (CoinTable.not_joins joins fun all => no all.1))
      fun q₄ sum pays top₄ thread₄ at10 at6' at14 at15 => ?_
    refine leads_joinRules (P := P) lib site.frame site.args site.away site.rules site.point
      site.box (by have := site.low; omega) state₃ kept₃ setup₃ top₄ thread₄ at10 at6' at14 at15
      fun q₅ heap₅ state₅ kept₅ setup₅ rules₅ top₅ thread₅ at10' at14' => ?_
    have state₆ := state₅.rule states state₁.holds state₁.kept fun s mem q one =>
      state₁.off s mem q (List.mem_append_right _ one)
    replace state₆ : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new₃ k₃ p bs
        b.txs.val hs₀ ds₀ hs₃ ds₁ ks t₃ n₃ m₁ heap₅ :=
      { state₆ with same := same_all state₁.same state₆.same }
    refine leads_joinForks (rest := 4 * G.fee + (D.cost + price b)) lib sort gl states here
      (by omega) (by omega) (by omega) cheap₃ site.frame site.args site.view site.away site.link
      site.thread site.chain site.more site.low site.box site.list site.at_bs known state₆ kept₅
      setup₅ rules₅ top₅ thread₅ at10' at14'
      (fun q' last_ h no => bad q' last_ h (CoinTable.not_joins joins fun all =>
        no fun on tx mem => (CoinTable.lockOf_true on).symm ▸ all.2.1 on tx mem))
      fun q₇ heap₇ new₇ hs₇ ds₇ k₇ met cheap₇ state₇ kept₇ setup₇ rules₇ on₇ top₇ thread₇ => ?_
    refine leads_joinScripts lib states here scripts_ (by omega) deep₃ (by omega) site.frame
      site.args site.place site.view site.away site.link site.thread site.chain site.caches
      site.caches' site.box site.list site.at_bs
      (fun tx mem o one => (known tx mem o one).elim fun e at_ => at_.1 ▸ rfl) order order' state₇
      kept₇ setup₇ rules₇ on₇ top₇ thread₇
      (fun q' last_ h no => bad q' last_ h (CoinTable.not_joins joins fun all => no all.2.2))
      fun q' last_ h pass => done q' last_ t₃ h
        ⟨costs, ⟨fees, joins, sum, pays⟩, fun on tx mem => CoinTable.lockOf_true on ▸ met on tx mem,
          pass⟩
  all_goals simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]

end BtcLean.Impl.ISA.RV64.Chain
