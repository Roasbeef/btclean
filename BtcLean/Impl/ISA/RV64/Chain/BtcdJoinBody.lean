import BtcLean.Impl.ISA.BlockRules.JoinUnique
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEnd
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinAmount
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinFast
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinForks
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinInputs
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinSetup

/-!
  # The checks of btcd's checkConnectBlock over its view on RV64

  Checked claims:
  * `leads_joinBody`: the function checks a block against the coins in its view. It returns no
    error exactly if all checks pass. Then the view has the coins behind the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Go.Given} {V : CoinMapView} {D : DeploymentView} {u : Nat → Word}
  {start m₁ heap : Memory} {ws hs₀ ds₀ hs ds ks new : List (Word × Nat)} {cost depth k n : Nat}
  {p : Word} {bs : List Word} {b : BtcLean.Block} {l : List BlockHeader} {P : ChainParams}
  {I : IndexView} {f : List (BitVec 8) → Word} {i : Nat} {T : Hash256 → List BlockHeader}
  {tip : Word} {best : List BlockHeader} {points : List (Nat × Hash256)}
  {active : Word → List BlockHeader → Prop}
  {seen : List BlockHeader → Prop} [Decidable (active 2#64 l)] [Decidable (active 3#64 l)]
  [Decidable (active 4#64 l)]
  {claim : (Nat → Word) → Memory → Prop} {t : CoinTable} {q : Nat → Word}
  {deep : Nat} {price : BtcLean.Block → Nat}

/-- The function accepts the block over the view `t`, and `t'` is the view behind the block. If
`quick` holds, it does not run the scripts. -/
def JoinAccepts (P : ChainParams) (quick : Prop) (active : Word → List BlockHeader → Prop)
    (l : List BlockHeader) (b : BtcLean.Block) [Decidable (active 2#64 l)]
    [Decidable (active 3#64 l)] [Decidable (active 4#64 l)] (t t' : CoinTable) : Prop :=
  t.JoinsBlock P.subsidyHalvingInterval
    (blockFlags P (ScriptHashOn b.header) active b.header l) (active 2#64 l)
    (fun t' => ¬quick →
      t'.ScriptsPass (blockFlags P (ScriptHashOn b.header) active b.header l) b.txs.val)
    l b.txs.val t'

/-- A condition that holds counts like the true one. -/
theorem CoinTable.lockOf_true {on : Prop} [Decidable on] (yes : on) {tx : Tx} :
    t.lockOf on l tx = t.lockOf True l tx := by
  unfold CoinTable.lockOf
  rw [decide_eq_true yes, decide_eq_true trivial]

/-- The checks behind the loop over the coins take at most this much from the heap. -/
def joinRest (G : Program) (D : DeploymentView) (price : BtcLean.Block → Nat)
    (b : BtcLean.Block) : Nat :=
  (3 * G.fee + 176) + ((b.txs.val.map (lockCost G D)).sum + (4 * G.fee + price b))

/-- All checks take at most this much. The view has at most `n` keys. -/
def joinBodyCost (G : Program) (V : CoinMapView) (D : DeploymentView)
    (price : BtcLean.Block → Nat) (b : BtcLean.Block) (n : Nat) : Nat :=
  3 * D.cost + (joinInputsCost G V b.txs.val n + joinRest G D price b)

set_option maxRecDepth 65536 in
/-- The function checks the block over the view `t`. -/
theorem leads_joinBody (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (most : SigOpLimit G S) (states : DeploymentStates G S D (u 10) seen active) (here : seen l)
    (index : IndexLibrary G I) (blocks : BlockLibrary G)
    (fast : FastSite G I S (u 10) f i T tip best points)
    (scripts_ : ScriptStates G S V D (u 10) deep price) (site : BtcdConnectArgs G S u l b P bs)
    (deep₁ : D.deep + 224 ≤ depth) (deep₂ : G.deep + 872 ≤ depth) (deep₃ : deep ≤ depth)
    (cheap : joinBodyCost G V D price b n ≤ k)
    (order : active 3#64 l → ScriptHashOn b.header) (order' : active 4#64 l → active 3#64 l)
    (below : t.Below l.length) (short : ∀ tx ∈ b.txs.val, ShortSpends t tx)
    (free : ∀ s ∈ fastLocks S (u 10), readLE m₁ s.1 4 = 0#64)
    (off_ : ∀ s ∈ fastLocks S (u 10), Away s ks)
    (state : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs b.txs.val hs₀
      ds₀ hs ds (fastLocks S (u 10) ++ ks) t n m₁ heap) (kept : JoinKept u p heap)
    (top : q 2 = u 2 + 18446744073709551384#64) (thread : q 27 = G.thread)
    (bad : ∀ q last, RuleError G D start ds₀ (fastLocks S (u 10) ++ ks) m₁ q last →
      (¬∃ t', JoinAccepts P (FastAddable S f T b.header.hash tip best points) active l b t t') →
        claim q last)
    (done : ∀ q last t',
      JoinDone G S V D start (u 13) p bs b.txs.val hs₀ ds₀ (fastLocks S (u 10) ++ ks) t'
        b.header.hash m₁ q last →
      JoinAccepts P (FastAddable S f T b.header.hash tip best points) active l b t t' →
        claim q last) :
    Leads G.p G.lib ⟨0x2fc1a8#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  classical
  delta joinBodyCost joinRest at cheap
  have gl' := gl.coins
  refine leads_joinSetup lib states here site (by omega) (by omega) (by omega)
    state kept top thread fun q₁ heap₁ hs₁ ds₁ state₁ kept₁ setup₁ regs₁ => ?_
  clear state kept top thread
  -- the errors of the loop before the lock times change again
  have error {q' : Nat → Word} {last : Memory}
      (h : JoinError G start (ds₁ ++ (fastLocks S (u 10) ++ ks)) heap₁ q' last) :
      RuleError G D start ds₀ (fastLocks S (u 10) ++ ks) m₁ q' last :=
    h.rules states state₁.holds state₁.kept state₁.same (state₁.others.fresh start)
  refine leads_joinInputs (rest := joinRest G D price b) lib gl' most deep₂
    (by delta joinRest; omega)
    site.frame site.args site.view site.away site.link site.thread site.chain site.field
    site.field' site.old site.box.txs site.list site.at_bs b.txs.val.length 0 0 0 _ n _ heap₁ new
    hs₁ t (Nat.zero_add _) (Nat.zero_le _) (by decide)
    (by delta joinRest; rw [List.drop_zero]; omega) short state₁.join kept₁ setup₁ regs₁
    (fun q' last h no => bad q' last (error h) fun ⟨_, yes⟩ =>
      no (yes.joins.elim fun fees one => ⟨_, fees, one.1⟩))
    fun q₃ heap₃ new₃ hs₃ k₃ n₃ t₃ fees joins fits cheap₃ state₃ kept₃ setup₃ top₃ thread₃ at6 at7
      at11 => ?_
  rw [List.drop_zero] at joins
  have known := (CoinTable.joins_known joins below).1
  delta joinRest at cheap₃
  refine leads_joinAmount (P := P) lib gl' (by omega) (by omega)
    site.frame site.args site.away site.link site.thread site.chain site.field site.field'
    site.rules site.box.txs site.list site.some state₃ kept₃ fits top₃ thread₃ at6 at7 at11
    (fun q' last h no => bad q' last (error h) (CoinTable.not_joins joins fun all => no all.1))
    fun q₄ small pays top₄ thread₄ at10 => ?_
  have state₄ := state₃.rule states state₁.holds state₁.kept fun s mem q one =>
    state₁.off s mem q (List.mem_append_right _ one)
  replace state₄ : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new₃ k₃ p bs
      b.txs.val hs₀ ds₀ hs₃ ds₁ (fastLocks S (u 10) ++ ks) t₃ n₃ m₁ heap₃ :=
    { state₄ with same := same_all state₁.same state₄.same }
  refine leads_joinFast (T := T) (f := f) (i := i) (tip := tip) (best := best) (points := points)
    lib states index blocks fast (by omega) site.frame site.args site.away site.chain free off_
    state₄ kept₃ setup₃ top₄ thread₄ at10
    fun q₅ heap₅ state₅ kept₅ setup₅ top₅ thread₅ at10' => ?_
  refine leads_joinForks (rest := 4 * G.fee + price b) lib sort gl states here
    (by omega) (by omega) (by omega) (by omega) site.frame site.args site.view site.away site.link
    site.thread site.chain site.more site.low site.box site.list site.at_bs known
    (by simp [blockFlags, joinFlags]) state₅ kept₅ setup₅ top₅ thread₅ at10'
    (fun q' last h no => bad q' last h (CoinTable.not_joins joins fun all =>
      no fun on tx mem => (CoinTable.lockOf_true on).symm ▸ all.2.1 on tx mem))
    fun q₇ heap₇ new₇ hs₇ ds₇ k₇ met cheap₇ state₇ kept₇ setup₇ top₇ thread₇ at10₇ at12 => ?_
  exact leads_joinScripts lib states scripts_ deep₃ (by omega) site.frame
    site.args site.place site.view site.away site.link site.thread site.chain site.caches
    site.caches' site.box site.list site.at_bs
    (fun tx mem o one => (known tx mem o one).elim fun e at_ => at_.1 ▸ rfl)
    (by simpa [blockFlags, joinFlags] using order) (by simpa [blockFlags, joinFlags] using order')
    state₇ kept₇ top₇ thread₇ at10₇ at12
    (fun q' last h no => bad q' last h (CoinTable.not_joins joins fun all => no all.2.2))
    fun q' last h pass => done q' last t₃ h
      ⟨⟨fees, joins, small, pays⟩, fun on tx mem => CoinTable.lockOf_true on ▸ met on tx mem, pass⟩

end BtcLean.Impl.ISA.RV64.Chain
