import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectWhole
import BtcLean.Impl.ISA.RV64.Chain.Model.BestPage
import BtcLean.Impl.ISA.RV64.Chain.Model.CoinProgram
import BtcLean.Impl.ISA.RV64.Chain.Model.ExtendTables
import BtcLean.Impl.ISA.RV64.Chain.Model.Page

/-!
  # btcd's connectBestChain runs in a simple program

  The best chain has the block `x` behind the genesis block. The new block `z` is on another
  chain, behind the block `y`.

  Checked claims:
  * `runs_connectBest`: all assumptions of the theorem about connectBestChain hold together,
    whatever the blocks are and whether checkConnectBlock accepts `y` and `z`. The function
    returns, and the best chain is the first choice.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus.Pow
open Go Wide

/-- The storage of the best chain. -/
def bestStore : BestStore where
  array := 0x0f001510#64
  room := 2
  status := [(0x0f001070#64, 1), (0x0f001170#64, 1), (0x0f001270#64, 1), (0x0f001370#64, 1)]
  dirty := ∅
  marks := [(0x0f001520#64, 8)]
  coins := []

/-- The state of the coins. The library has loaded the block `z`. -/
def bestCoins (D : Ledger) (x z : BtcLean.Block) : CoinState where
  chain := [x]
  ahead := none
  view := none
  inputs := none
  count := 2
  stored := D.stored
  blocks p B _ := p = 0x0f001528#64 ∧ B = z
  spent _ _ := False

variable {D : Ledger} {x y z : BtcLean.Block} {S : Given}

/-- The library calls take less than 64 MiB. -/
private theorem best_cheap
    (small : D.params.genesis.size + x.size + y.size + z.size ≤ 6000) :
    chosenCost (coined D) indexMaps (ledger D) 2 0 [z, y] [x] ≤ 0x400 * 0x10000 := by
  have some := (spendCount_le z).trans (Block.strippedSize_le_size z)
  have count : chosenCount (ledger D) 2 [z, y] [x] ≤ 90002 := by
    unfold chosenCount switchCount
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change _ + D.params.genesis.size ≤ _
    omega
  unfold chosenCost
  generalize chosenCount (ledger D) 2 [z, y] [x] = T at *
  simp only [bestSwitchCost, bestNodesCost, nodesCost, reorganizeCost, checkCost, openCost,
    verifyCost, detachCost, attachCost, loopCost, connectStepCost, extendCost, List.length_cons,
    List.length_nil, List.headD_cons]
  change _ + (4 * (8 * (2 + 4 * z.size + 1)) + 80 * spendCount z + 48 + 48 + 9 * 0x10000) +
    5 * 0x10000 ≤ _
  have cost : (ledger D).cost T = 8 * (T + 1) := rfl
  have fee : (coined D).fee = 0x10000 := rfl
  have total (n : Nat) : indexMaps.total n = 48 := rfl
  simp only [cost, fee, total]
  omega

/-- The two chains, and the genesis block alone. -/
private theorem best_known
    (chain : ChainAt (coined D) S 0x0f001200#64 [z.header, y.header, D.params.genesis.header])
    (chain' : ChainAt (coined D) S 0x0f001300#64 [x.header, D.params.genesis.header])
    (up : readLE S.start 0x0f001200#64 8 = 0x0f001100#64 ∧
      readLE S.start 0x0f001100#64 8 = 0x0f001000#64 ∧
      readLE S.start 0x0f001300#64 8 = 0x0f001000#64)
    (one : KnownBlock (ledger D) D.stored ((ledger D).after []) x)
    (two : KnownBlock (ledger D) D.stored ((ledger D).after []) y)
    (three : KnownBlock (ledger D) D.stored ((ledger D).after [y]) z) :
    KnownAt (coined D) (ledger D) S bestStore.status D.stored 0x0f001000#64 0x0f001200#64 [z, y] ∧
      KnownAt (coined D) (ledger D) S bestStore.status D.stored 0x0f001000#64 0x0f001300#64
        [x] := by
  have back₁ : back S 0x0f001200#64 1 = 0x0f001100#64 := up.1
  have back₂ : back S 0x0f001200#64 2 = 0x0f001000#64 := by
    rw [← back_next, back₁]
    exact up.2.1
  have back₃ : back S 0x0f001300#64 1 = 0x0f001000#64 := up.2.2
  refine ⟨⟨chain, back₂, fun j le => ?_, fun j B at_ => ?_⟩,
    ⟨chain', back₃, fun j le => ?_, fun j B at_ => ?_⟩⟩
  · have le : j ≤ 2 := le
    interval_cases j
    · exact .tail _ (.tail _ (.head _))
    · rw [back₁]
      exact .tail _ (.head _)
    · rw [back₂]
      exact .head _
  · match j with
    | 0 => exact Option.some.inj at_ ▸ three
    | 1 => exact Option.some.inj at_ ▸ two
    | j + 2 => cases at_
  · have le : j ≤ 1 := le
    interval_cases j
    · exact .tail _ (.tail _ (.tail _ (.head _)))
    · rw [back₃]
      exact .head _
  · match j with
    | 0 => exact Option.some.inj at_ ▸ one
    | j + 1 => cases at_

/-- The chain with `x` is the first choice among the chains without the new block. -/
private theorem best_first
    (known : KnownAt (coined D) (ledger D) S bestStore.status D.stored 0x0f001000#64
      0x0f001200#64 [z, y])
    (known' : KnownAt (coined D) (ledger D) S bestStore.status D.stored 0x0f001000#64
      0x0f001300#64 [x])
    (up : readLE S.start 0x0f001200#64 8 = 0x0f001100#64)
    (root : D.stored D.params.genesis.header.hash = some D.params.genesis) (valid : D.right x)
    (first : chainWork [y.header, D.params.genesis.header] ≤
      chainWork [x.header, D.params.genesis.header]) :
    ChainChoice (coined D) (ledger D) S bestStore.status D.stored 0x0f001000#64 (fun _ => 0#64)
      0x0f001200#64 0x0f001300#64 [x] where
  tip := known'
  root := root
  valid j B at_ := by
    match j with
    | 0 => exact Option.some.inj at_ ▸ valid
    | j + 1 => cases at_
  checked _ _ _ _ bit := absurd rfl bit
  failed _ _ _ bit := absurd rfl bit
  most a bs one other more := by
    have mem := one.status 0 (Nat.zero_le _)
    have least : KnownAt (coined D) (ledger D) S bestStore.status D.stored 0x0f001000#64
        0x0f001000#64 [] := known'.base ▸ known'.drop (k := 1) le_rfl
    have middle : KnownAt (coined D) (ledger D) S bestStore.status D.stored 0x0f001000#64
        0x0f001100#64 [y] := by
      have := known.drop (k := 1) (by simp)
      rwa [show back S 0x0f001200#64 1 = 0x0f001100#64 from up] at this
    refine absurd more (not_lt.mpr ?_)
    simp only [bestStore, back, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true]
      at mem
    rcases mem with eq | eq | eq | eq
    · obtain rfl : a = 0x0f001000#64 := by bv_omega
      rw [one.unique least]
      change chainWork [D.params.genesis.header] ≤ chainWork [x.header, D.params.genesis.header]
      simp only [chainWork, List.map_cons, List.sum_cons]
      omega
    · obtain rfl : a = 0x0f001100#64 := by bv_omega
      rw [one.unique middle]
      exact first
    · obtain rfl : a = 0x0f001200#64 := by bv_omega
      exact absurd rfl other
    · obtain rfl : a = 0x0f001300#64 := by bv_omega
      rw [one.unique known']

/-- connectBestChain returns in this program. The rules for the blocks are the only
assumptions about them, besides their sizes. -/
theorem runs_connectBest (D : Ledger) (x y z : BtcLean.Block) (place : D.place = 0x0f001538#64)
    (limit : D.pow.powLimit < 2 ^ 256)
    (root : D.stored D.params.genesis.header.hash = some D.params.genesis)
    (one : KnownBlock (ledger D) D.stored ((ledger D).after []) x)
    (two : KnownBlock (ledger D) D.stored ((ledger D).after []) y)
    (three : KnownBlock (ledger D) D.stored ((ledger D).after [y]) z) (valid : D.right x)
    (first : chainWork [y.header, D.params.genesis.header] ≤
      chainWork [x.header, D.params.genesis.header])
    (small : D.params.genesis.size + x.size + y.size + z.size ≤ 6000) :
    ∃ (S : Given) (u : Nat → Word) (m : Memory),
      KnownAt (coined D) (ledger D) S bestStore.status D.stored 0x0f001000#64 (u 11) [z, y] ∧
      ChainChoice (coined D) (ledger D) S bestStore.status D.stored 0x0f001000#64
        (fun _ => 0#64) (u 11) 0x0f001300#64 [x] ∧
      Leads (coined D).p (coined D).lib ⟨btcdRV64BestConnectBase, u, m⟩ fun q => ∃ s t W c,
        BestChosen (coined D) indexMaps (ledger D) S m bestStore.ranges u 0x0f0014b0#64
          0x0f0014f0#64 0x0f001000#64 bestStore (bestCoins D x z)
          (fun _ => 0#64) [z, y]
          (chosenCount (ledger D) 2 [z, y] [x]) q.regs q.mem s t W c := by
  obtain ⟨S, u, m, args, call⟩ := exists_called (serve := coinServe D) rfl rfl [] (by decide)
    (fun k => if k = 10 then 0x0f001400#64 else if k = 11 then 0x0f001200#64 else
      if k = 12 then 0x0f001528#64 else 0#64)
    (spill := 24) (depth := 1176 + 288) (calls := 0x400) (by decide) (by decide) (by decide)
  have u10 := args 10 (by decide) (by decide) (by decide)
  have u11 := args 11 (by decide) (by decide) (by decide)
  have u12 := args 12 (by decide) (by decide) (by decide)
  have u13 := args 13 (by decide) (by decide) (by decide)
  simp only [reduceIte, Nat.reduceEqDiff] at u10 u11 u12 u13
  obtain ⟨m', page, frozen, build⟩ := call.page (bestBytes_length
    ⟨D.params.genesis.header, x.header, y.header, z.header, 0, 0, 0x5edb68⟩) (by decide)
  have far : Away (u 2 + 8#64, 24) [(0x0f001000#64, 1404)] :=
    (call.behind 1404 (by decide)).separate.1
  obtain ⟨start, e, able⟩ := build bestInputs (bestRanges u 0x0f0014b0#64 0x0f0014f0#64)
    bestStore.ranges (by delta bestInputs reorgInputs; region) (by delta bestRanges; region)
    (by simp only [bestStore, BestStore.ranges, List.cons_append, List.nil_append]; region)
    (by
      simp only [bestStore, BestStore.ranges, List.cons_append, List.nil_append]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩
      all_goals simp only [List.cons_append, List.nil_append]
      all_goals region)
    (by
      delta bestInputs reorgInputs bestRanges
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals region)
  obtain ⟨chain, chain', sy, sz, fields, lock, set, lock', view, nodes, none, up⟩ :=
    page.left.reorg (serve := coinServe D) S ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩
  obtain ⟨tab, tab', sg, sx⟩ := page.left.tables (show 0x5edb68 < 2 ^ 64 by decide)
  obtain ⟨message, hash, previous⟩ := page.best (serve := coinServe D) S
  have more : Extends (S.keep m' reorgInputs) (S.keep m' bestInputs) :=
    ⟨fun x own => own.imp_right fun ⟨s, mem, hit⟩ => ⟨s, by
      delta bestInputs
      exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ mem)))), hit⟩, fun _ _ => rfl⟩
  have more' : Extend S (S.keep m' bestInputs) := fun x own => ⟨e.sub x own, e.same x own⟩
  replace chain := more.chain chain
  replace chain' := more.chain chain'
  obtain ⟨known, known'⟩ := best_known chain chain' up one two three
  have choice := best_first known known' up.1 root valid first
  obtain ⟨rt, big, blocks, lib, coins, undo⟩ := coined_library (D := D) (b := u 10)
  have here {k n : Nat} {al : Nat} (step : k % al = 0) (fit : 8 % al = 0) (le : k + n ≤ 0x1000) :
      Owned access.readable access.writable al (BitVec.ofNat 64 (0x0f001000 + k), n) :=
    page_owned step fit le
  refine ⟨S.keep m' bestInputs, u, m', u11 ▸ known, u11 ▸ choice,
    (leads_connectBest (g := 0x34beb0#64) (g' := 0x34bfc0#64) (s := bestStore) (B := z) (bs := [y])
      (c := bestCoins D x z) (t := 0x0f001300#64) (W := fun _ => 0#64) rt big blocks lib coins
      undo ?db (by exact id) (SwitchTypes.extend call.switch more')
      (BtcdTypes.extend call.types more') (LogTypes.extend call.logTypes more')
      (e.constant call.list) (e.constant call.element) (e.constant call.closure)
      (e.constant call.output) (e.logger call.info) (call.best.frozen frozen)
      (call.jumps.frozen frozen) (call.lock.frozen frozen) (call.index.frozen frozen)
      (call.view.frozen frozen)
      (connect_parts (call.best.frozen frozen) (call.accept.frozen frozen))
      (switch_parts (call.best.frozen frozen) (call.accept.frozen frozen))
      (verify_parts (call.best.frozen frozen)) nofun (depth := 0x1000 + 1176) ?deep ?deep'
      start ?able call.spill ?site ?off ?store ?cache ?cache' ?heap ?held (u11 ▸ choice)
      (u11 ▸ known) rfl ?block (fun _ _ _ => trivial) limit
      (show 1 + 1 < 2 ^ 27 by decide) (show 1 < 2 ^ 27 by decide) ?shown ?own
      ?shown' ?previous (by rw [u13]; rfl) (best_cheap small)).mono fun q back => back.out⟩
  case db =>
    exact database rfl (e.constant call.update) (by decide) (by decide)
      (keep_within (by simp [bestInputs])) tab'
  case deep => exact le_rfl
  case deep' => exact show 0 + 664 ≤ 0x1000 + 1176 by decide
  case able =>
    simp only [bestStore, BestStore.ranges, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals exact able _ (by region) (by delta bestInputs reorgInputs; region)
  case site =>
    rw [u10]
    exact ⟨(here (k := 1184) (n := 16) (by decide) (by decide) (by decide)).toShown,
      keep_within (by simp [bestInputs, reorgInputs]), fields.1, fields.2,
      here (k := 1200) (n := 64) (by decide) (by decide) (by decide),
      here (k := 1264) (n := 32) (by decide) (by decide) (by decide)⟩
  case off => exact page_off (n := 1404) (by decide) (by region)
  case store =>
    rw [u10]
    have eq : readLE m' (0x0f001400#64 + 32#64) 8 = databaseTable := tab
    have entry := e.constant call.viewed
    refine ⟨(here (k := 1056) (n := 16) (by decide) (by decide) (by decide)).toShown,
      keep_within (by simp [bestInputs]), ?_, ?_, ?_, by decide⟩
    all_goals
      dsimp only [Given.keep]
      rw [eq]
    · exact ⟨by decide, by decide, fun _ _ => trivial⟩
    · exact entry.own
    · exact Pinned.read_words (l := [0x34beb0#64]) entry.mapped (i := 0) (by decide)
  case cache =>
    rw [u10]
    exact (here (k := 1208) (n := 8) (by decide) (by decide) (by decide)).toShown
  case cache' =>
    rw [u10]
    exact Within.part (keep_within (r := (0x0f0014b0#64, 16)) (by simp [bestInputs])) (by region)
  case held =>
    refine ⟨fun _ _ => id, show 1 < 2 by decide, ?_⟩
    rintro p B n ⟨rfl, rfl⟩
    have eq : D.hashOf 0x0f001528#64 = 0x0f001538#64 := place
    exact ⟨three.stored, eq ▸ HashIn.of hash⟩
  case block => exact ⟨u12, rfl⟩
  case shown =>
    rw [u12]
    exact (here (k := 1320) (n := 8) (by decide) (by decide) (by decide)).toShown
  case own =>
    rw [u12]
    exact keep_within (by simp [bestInputs])
  case shown' =>
    rw [u12]
    have eq : (S.keep m' bestInputs).data 0x0f001528#64 = 0x0f001558#64 := message
    rw [eq]
    exact (here (k := 1368) (n := 1) (by decide) (by decide) (by decide)).toShown
  case previous =>
    rw [u12]
    have eq : (S.keep m' bestInputs).data 0x0f001528#64 = 0x0f001558#64 := message
    rw [eq]
    exact previous
  case heap =>
    have at_ : ViewIn (coined D) (S.keep m' bestInputs) m' 0x0f0014f0#64 0x0f001510#64
        0x0f001300#64 2 [x.header, D.params.genesis.header] := by
      refine ⟨chain', view.1, view.2.1, view.2.2, le_rfl, fun k lt => ?_⟩
      have lt : k < 2 := lt
      interval_cases k
      · exact nodes.1.trans known'.base.symm
      · exact nodes.2
    refine ⟨lock, lock', ?marks, nofun, at_, nofun,
      here (k := 1296) (n := 16) (by decide) (by decide) (by decide), ?bytes, ?status, ?single,
      ?apart, ?apart₁, ?apart₂, ?off⟩
    case marks =>
      rw [show 0x0f0014b0#64 + 56#64 = 0x0f0014e8#64 from rfl, set]
      exact ⟨by decide, (here (k := 1312) (n := 8) (by decide) (by decide) (by decide)).toShown,
        ⟨_, .head _, .refl⟩, [], none, rfl⟩
    case status =>
      intro a mem
      simp only [bestStore, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true]
        at mem
      rcases mem with eq | eq | eq | eq <;> rw [eq]
      · exact sg
      · exact sy
      · exact sz
      · exact sx
    all_goals
      simp only [bestStore, BestStore.ranges, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      repeat' apply And.intro
      all_goals first
        | exact page_off (n := 1404) (by decide) (by region)
        | region
        | exact fun ne => absurd rfl ne
        | exact fun _ => by region
        | exact here (k := 112) (by decide) (by decide) (by decide)
        | exact here (k := 368) (by decide) (by decide) (by decide)
        | exact here (k := 624) (by decide) (by decide) (by decide)
        | exact here (k := 880) (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Chain.Model
