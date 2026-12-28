import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessBlock
import BtcLean.Impl.ISA.RV64.Chain.Model.ProcessProgram
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsBlockAccept
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsBlockSanity

/-!
  # btcd's ProcessBlock runs in a simple program

  The best chain only has the genesis block, and the new block comes behind it. No orphan waits
  for it.

  Checked claims:
  * `runs_processBlock`: all assumptions of the theorem about ProcessBlock hold together,
    whatever the new block is and whether checkConnectBlock accepts it. The function returns
    the answer that the theorem describes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go Wide

variable {D : Ledger} {B : BtcLean.Block}

/-- The check of the block is cheap. -/
private theorem sanity_cheap {txs : List Tx} (few : txs.length ≤ 10)
    (scripts : scriptCount txs ≤ 50) (size : (txs.map Tx.strippedSize).sum ≤ 6000) :
    sanityCost (program (processServe D)) sets txs ≤ 0x3000000 := by
  have fee : (program (processServe D)).fee = 0x10000 := rfl
  have costs : eachCost (program (processServe D)) sets txs ≤
        0x40000 * txs.length + 56 * scriptCount txs ∧
      hashCost (program (processServe D)) txs =
        0x40000 * txs.length + 2 * (txs.map Tx.strippedSize).sum ∧
      countsCost (program (processServe D)) txs = 0x20000 * scriptCount txs ∧
      idsCost (program (processServe D)) txs =
        0x60000 * txs.length + 2 * (txs.map Tx.strippedSize).sum := by
    clear few scripts size
    induction txs with
    | nil => exact ⟨le_rfl, rfl, rfl, rfl⟩
    | cons tx txs ih =>
      have ins : (slots tx).length = tx.body.inputs.val.length := by
        rw [← slots_inputs, List.length_map]
      have total : sets.total tx.body.inputs.val.length = 56 * tx.body.inputs.val.length := rfl
      simp only [eachCost, hashCost, countsCost, idsCost, scriptCount, List.map_cons,
        List.sum_cons, List.length_cons, idCost, countCost, total, ins, fee] at ih ⊢
      omega
  have total : sets.total txs.length = 56 * txs.length := rfl
  obtain ⟨each, hash, count, ids⟩ := costs
  rw [sanityCost, bodyCost, calcCost, storeCost, moveRoom, hash, count, ids, total, fee]
  omega

/-- The checks and the choice of the chain are cheap. -/
private theorem process_cheap (count : B.txs.val.length ≤ 10)
    (small : D.params.genesis.size + B.size ≤ 6000) {i j : Nat} (one : i ≤ 1)
    (le : j ≤ 1 + 2 * B.size) :
    joinCost (program (processServe D)) indexMaps (ledger D) B i 1 0 [] [] j ≤ 0x4800000 := by
  have some := (spendCount_le B).trans (Block.strippedSize_le_size B)
  have sum : (B.txs.val.map Tx.strippedSize).sum ≤ 6000 := by
    have := B.strippedSize_le_size
    rw [block_strippedSize] at this
    omega
  have fee : (program (processServe D)).fee = 0x10000 := rfl
  have checks : witnessCost (program (processServe D)) B.txs.val ≤ 0x1800000 := by
    have ids (txs : List Tx) : idsCost (program (processServe D)) txs =
        0x60000 * txs.length + 2 * (txs.map Tx.strippedSize).sum := by
      induction txs with
      | nil => rfl
      | cons tx txs ih =>
        simp only [idsCost, idCost, List.map_cons, List.sum_cons, List.length_cons, fee] at ih ⊢
        omega
    rw [witnessCost, calcCost, storeCost, moveRoom, ids, fee]
    omega
  have number : chosenCount (ledger D) j [B] [] ≤ 102001 := by
    unfold chosenCount switchCount
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change _ + D.params.genesis.size ≤ _
    omega
  unfold joinCost joinRestCost chosenCost
  generalize chosenCount (ledger D) j [B] [] = T at *
  simp only [contextCost, contextBodyCost, bestSwitchCost, bestNodesCost, nodesCost,
    reorganizeCost, checkCost, openCost, verifyCost, detachCost, attachCost, loopCost,
    connectStepCost, extendCost, List.length_cons, List.length_nil, List.headD_cons]
  have cost (n : Nat) : (ledger D).cost n = 8 * (n + 1) := rfl
  have total (n : Nat) : indexMaps.total n = 48 := rfl
  simp only [cost, fee, total]
  omega

/-- ProcessBlock returns in this program. The assumptions about the blocks are those that the
caller of the function has checked, besides their sizes. -/
theorem runs_processBlock (D : Ledger) (B : BtcLean.Block) (place : D.place = 0x0f800318#64)
    (usable : Usable D.pow) (limit : D.pow.powLimit < 2 ^ 256)
    (heights : (headerParams D.pow D.params).version.bip34Height < 2 ^ 31 ∧
      (headerParams D.pow D.params).version.bip66Height < 2 ^ 31 ∧
      (headerParams D.pow D.params).version.bip65Height < 2 ^ 31)
    (positive : 0 < D.pow.powLimit) (bounds : D.pow.RetargetArithmeticBounded)
    (valid : (D.pow.deriveTarget D.params.genesis.header.bits).isSome)
    (fixed : D.pow.noRetargeting = true → D.params.genesis.header.bits = D.pow.powLimitCompact)
    (one : D.params.scriptFlags.checkSequenceVerifyHeight ≤ 1)
    (two : D.params.scriptFlags.segwitHeight ≤ 1)
    (root : D.stored D.params.genesis.header.hash = some D.params.genesis)
    (known : D.stored B.header.hash = some B)
    (new : B.header.hash ≠ D.params.genesis.header.hash)
    (link : B.header.prevBlockHash = D.params.genesis.header.hash)
    (work : powVerdict D.pow.powLimit B.header true = none) (body : BodyChecked B)
    (count : B.txs.val.length ≤ 10) (scripts : scriptCount B.txs.val ≤ 50)
    (small : D.params.genesis.size + B.size ≤ 6000)
    (fits : (boxedInput 0 B (joinParams D B)).length ≤ 0x100000) :
    ∃ (S : Given) (u : Nat → Word) (m : Memory) (bxs : List Word)
      (f : List (BitVec 8) → Word),
      BlocksAt (program (processServe D)) indexMaps (ledger D) S m 0x0f800000#64 0x0f800200#64
        0x0f800240#64 joinStore 0x0f800100#64 (joinCoins D) (fun _ => 3#64) f
        (genesisTree (headerParams D.pow D.params)) joinMap 1 ∧
      orphanPool.holds S m 0x0f800000#64 [(orphanCell, 144)] (fun _ => none) ∧
      NewBlock (program (processServe D)) (ledger D) S (joinCoins D).stored (u 11) bxs B ∧
      Leads (program (processServe D)).p (program (processServe D)).lib
        ⟨btcdRV64BlockProcessBase, u, m⟩
        (Returned (program (processServe D)) ⟨btcdRV64BlockProcessBase, u, m⟩
          (joinRanges u 0x0f800000#64 0x0f800200#64 0x0f800240#64 (u 11) ++
            (boxCells bxs ++ ([] ++ (joinMap ++ [(orphanCell, 144)])) ++ joinStore.ranges))
          0x8000000
          (ProcessAnswer (program (processServe D)) indexMaps (ledger D) orphanPool S m
            ([(u 11 + 8#64, 64)] ++
              (boxCells bxs ++ ([] ++ (joinMap ++ [(orphanCell, 144)])) ++ joinStore.ranges))
            0x0f800000#64 0x0f800200#64 0x0f800240#64 (u 11)
            (· = (0x100000000#64 : Word).toNat % 2 ^ 40) (joinCoins D)
            (genesisTree (headerParams D.pow D.params)) (fun _ => none) B
            fun bs => KnownAt (program (processServe D)) (ledger D) S joinStore.status
              (joinCoins D).stored (f (hashKey (firstHash (ledger D))))
              (f (hashKey B.header.prevBlockHash)) bs)) := by
  have even := restAt_even 0 B
  obtain ⟨S, u, bxs, args, call⟩ := exists_boxed_in (processed_box (D := D)) B 0 (by decide)
    (joinParams D B) (by omega) fits
    (fun k => if k = 10 then 0x0f800000#64 else if k = 11 then 0x0f8002b0#64 else 0#64)
    (spill := 24) (depth := 1592 + 288) (cost := 0x8000000) (by decide) (by decide) (by decide)
  have u10 := args 10 (by decide) (by decide) (by decide)
  have u11 := args 11 (by decide) (by decide) (by decide)
  have u12 := args 12 (by decide) (by decide) (by decide)
  simp only [reduceIte, Nat.reduceEqDiff] at u10 u11 u12
  have box := call.box
  have width := B.txs.2
  obtain ⟨m', whole, frozen, rest, build⟩ := call.paged
    (bytes := joinPage (restAt 0 B) D.pow D.params.genesis.header (S.data 0x0f001000#64).toNat
      (S.data (0x0f001000#64 + 72#64)).toNat B.txs.val.length B.header.hash 0 0 ++ orphanBytes)
    (n := 968) (by rw [List.length_append, joinPage_length, orphanBytes_length]) (by decide)
  have page := whole.left
  have cell := whole.right
  rw [joinPage_length] at cell
  simp only [Nat.reduceAdd] at cell
  have low : restAt 0 B < 2 ^ 63 := by
    have := restAt_length 0 B (joinParams D B)
    omega
  obtain ⟨message, cells, txs, slice, complete, hash⟩ := page.joinBox S
    ⟨BitVec.isLt _, BitVec.isLt _, by omega⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at message txs
  have sep := (call.page 968 (by decide)).separate
  have clear : ∀ r ∈ boxCells bxs, Apart (u 2 + 8#64, 24) r ∧ Apart (0x0f800000#64, 968) r :=
    fun r mem => ⟨sep.1 r (by simp [mem]), sep.2.1 r (by simp [mem])⟩
  have far : Apart (u 2 + 8#64, 24) (0x0f800000#64, 968) := sep.1 _ (by simp)
  have pairs : (boxCells bxs).Pairwise Apart := separate_pairs sep.2.2
  have writes : Changes [(0x0f800000#64, 968)] S.start m' := rest
  have mine : Covered (joinRanges u 0x0f800000#64 0x0f800200#64 0x0f800240#64 0x0f8002b0#64)
      [(u 2 + 8#64, 24), (0x0f800000#64, 968)] := by
    delta joinRanges
    region
  have page_ : Covered (joinMap ++ joinStore.ranges) [(0x0f800000#64, 968)] := by
    simp only [joinMap, joinStore, BestStore.ranges, List.cons_append, List.nil_append]
    region
  have pool_ : Covered [(orphanCell, 144)] [(0x0f800000#64, 968)] := by region
  have inner : Covered joinInputs [(0x0f800000#64, 968)] := by
    delta joinInputs
    region
  have split : ∀ r ∈ boxCells bxs ++ ([] ++ (joinMap ++ [(orphanCell, 144)])) ++ joinStore.ranges,
      r ∈ boxCells bxs ∨ r ∈ joinMap ++ joinStore.ranges ∨ r = (orphanCell, 144) :=
    fun r mem => by
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · exact .inl mem
        · rcases List.mem_append.mp (show r ∈ joinMap ++ [(orphanCell, 144)] from mem) with
            mem | mem
          · exact .inr (.inl (List.mem_append_left _ mem))
          · exact .inr (.inr (List.mem_singleton.mp mem))
      · exact .inr (.inl (List.mem_append_right _ mem))
  have uses : Covered (boxCells bxs ++ ([] ++ (joinMap ++ [(orphanCell, 144)])) ++
      joinStore.ranges) ([(u 2 + 8#64, 24), (0x0f800000#64, 968)] ++ boxCells bxs) :=
    fun r mem => by
      rcases split r mem with mem | mem | rfl
      · exact ⟨r, List.mem_append_right _ mem, .refl⟩
      · obtain ⟨q, one, part⟩ := page_ r mem
        exact ⟨q, List.mem_append_left _ (.tail _ one), part⟩
      · obtain ⟨q, one, part⟩ := pool_ _ (.head _)
        exact ⟨q, List.mem_append_left _ (.tail _ one), part⟩
  have apart : Separate (joinRanges u 0x0f800000#64 0x0f800200#64 0x0f800240#64 0x0f8002b0#64)
      (boxCells bxs ++ ([] ++ (joinMap ++ [(orphanCell, 144)])) ++ joinStore.ranges) := by
    refine separate_of ?_ fun r mem => ?_
    · delta joinRanges holdRanges
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true, List.Pairwise.nil]
      repeat' apply And.intro
      all_goals region
    · have rest : Away r (joinMap ++ joinStore.ranges) ∧ Apart r (orphanCell, 144) := by
        revert r
        delta joinRanges holdRanges
        simp only [joinMap, joinStore, BestStore.ranges, List.cons_append, List.nil_append,
          List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        repeat' apply And.intro
        all_goals region
      intro r' mem'
      rcases split r' mem' with mem' | mem' | rfl
      · obtain ⟨q, one, part⟩ := mine r mem
        have := clear r' mem'
        rcases List.mem_pair.mp one with rfl | rfl
        · exact fun x hit => this.1 x (part x hit)
        · exact fun x hit => this.2 x (part x hit)
      · exact rest.1 r' mem'
      · exact rest.2
  have away : ∀ r ∈ joinRanges u 0x0f800000#64 0x0f800200#64 0x0f800240#64 0x0f8002b0#64,
      Away r joinInputs := by
    delta joinRanges holdRanges joinInputs
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals region
  obtain ⟨start, ext, able⟩ := build joinInputs _ _ inner (covered_front mine) uses apart away
  obtain ⟨node, state⟩ := join_blocks (serve := processServe D) (S := S) page root valid fixed
  obtain ⟨bytes, small', extend, code₀⟩ := call.base
  have more : Extend (given (parts bytes)) (S.keep m' joinInputs) := fun x own => by
    obtain ⟨own', eq⟩ := extend x own
    exact ⟨ext.sub x own', (ext.same x own').trans eq⟩
  have code : Frozen access (first (parts bytes)) m' := code₀.trans frozen
  have accept := (accept_linked small').frozen code
  have best := (best_linked small').frozen code
  have hash_ := (hash_linked small').frozen code
  obtain ⟨lib, coins, undo, save, look, asks, orphans⟩ :=
    processed_library (D := D) (b := 0x0f800000#64)
  have libs : ProcessLibs (program (processServe D)) indexMaps (ledger D) orphanPool
      0x0f800000#64 0x34beb0#64 0x34bfc0#64 :=
    ⟨⟨processed_box.rt, processed_box.big, processed_box.blocks, lib, coins, undo, save, id,
      fun _ _ _ => trivial, limit⟩, look, asks, orphans⟩
  have given_ := join_given (V := indexMaps) (serve := processServe D) rfl rfl small' more page
    low usable (by decide) (by decide)
  have here {k n al : Nat} (step : k % al = 0) (fit : 8 % al = 0) (le : k + n ≤ 0x1000) :
      Owned access.readable access.writable al (BitVec.ofNat 64 (0x0f800000 + k), n) :=
    far_owned step fit le
  have fields := page.joinChain low usable.small (by decide) (by decide)
  have free : LockAt m' (0x0f800000#64 + 124#64) 0#64 0#64 0#64 := fields.2.2.2.2.1
  have data : (S.keep m' joinInputs).data 0x0f8002b0#64 = S.data 0x0f001000#64 := message
  have data' : (S.keep m' joinInputs).data (0x0f8002b0#64 + 72#64) =
      S.data (0x0f001000#64 + 72#64) := txs
  have new' : NewBlock (program (processServe D)) (ledger D) (S.keep m' joinInputs)
      (joinCoins D).stored 0x0f8002b0#64 bxs B := {
    box := box_copy box ext
      (here (k := 0x2b0) (n := 104) (by decide) (by decide) (by decide)).toShown
      (keep_within (by simp [joinInputs])) (keep_within (by simp [joinInputs])) data data'
      ⟨slice.len, slice.small, slice.room⟩ complete
    boxes := fun i lt => by
      rw [call.links i lt, data', ext.data (box.txs.at_ lt).2.1]
    size := by omega
    work := work
    body := body
    fresh := joinCoins_ne new }
  have held : orphanPool.holds (S.keep m' joinInputs) m' 0x0f800000#64 [(orphanCell, 144)]
      (fun _ => none) := empty_pool cell
  refine ⟨S.keep m' joinInputs, u, m', bxs, _, state, held, u11 ▸ new', ?_⟩
  rw [u11]
  have parent : KnownAt (program (processServe D)) (ledger D) (S.keep m' joinInputs)
      joinStore.status (joinCoins D).stored
      (valueIn m' [0x0f800280#64] (hashKey (firstHash (ledger D))))
      (valueIn m' [0x0f800280#64] (hashKey B.header.prevBlockHash)) [] := by
    rw [link, show firstHash (ledger D) = D.params.genesis.header.hash from rfl, node]
    have := state.choice.tip
    rwa [show firstHash (ledger D) = D.params.genesis.header.hash from rfl, node] at this
  have context := join_context (serve := processServe D) rfl call.contextLibs call.logger
    call.null ext page low even usable call.rest heights positive bounds valid fixed one two
    (by decide) (by decide)
  have clock := page.joinClock
  have here' {k n al : Nat} (step : k % al = 0) (fit : 8 % al = 0) (le : k + n ≤ 0x1000) :
      Owned access.readable access.writable al (BitVec.ofNat 64 (0x0f800000 + k), n) :=
    far_owned step fit le
  have first' : Within (S.keep m' joinInputs).I (0x0f800000#64, 124) :=
    keep_within (by simp [joinInputs])
  have second : Within (S.keep m' joinInputs).I (0x0f800094#64, 92) :=
    keep_within (by simp [joinInputs])
  have given' : ProcessGiven (program (processServe D)) indexMaps (ledger D)
      (S.keep m' joinInputs) 0x0f800000#64 0x0f800200#64 0x0f800240#64 0x100000000#64
      0x34beb0#64 0x34bfc0#64 sets (· = (0x100000000#64 : Word).toNat % 2 ^ 40) := {
    best := given_
    sanity := (call.libs 0x100000000#64).more ext
    clock := ⟨first'.part (by region), clock.1, clock.2, (call.libs 0x100000000#64).clock⟩
    net := context.net
    query := Constant.extend (queryClosureType_loaded small') more
    save := Constant.extend (storeClosureType_loaded small') more
    trace := ⟨_, _, _, more.extends.logger (traceLogger rfl small')⟩
    debug := ⟨_, _, _, ext.logger call.logger⟩
    maps := (here' (k := 216) (n := 16) (by decide) (by decide) (by decide)).toShown
    mapsOwn := second.part (by region)
    points := (here' (k := 8) (n := 8) (by decide) (by decide) (by decide)).toShown
    pointsOwn := first'.part (by region)
    none := fields.1 }
  have a := call.contextCode
  have s := call.code
  have processCode : ProcessCode (program (processServe D)) (ledger D) orphanPool m' := {
    best := ⟨best, (jumps_linked small').frozen code, (lock_linked small').frozen code,
      (index_linked small').frozen code, (view_linked small').frozen code,
      connect_parts best accept, switch_parts best accept, verify_parts best, nofun⟩
    context := ⟨a.jumps.frozen frozen, a.work.frozen frozen, a.header.frozen frozen,
      a.context.frozen frozen, a.points.frozen frozen, a.time.frozen frozen,
      a.block.frozen frozen, a.witness.frozen frozen, a.merkle.frozen frozen,
      a.sizes.frozen frozen⟩
    sanity := ⟨s.jumps.frozen frozen, s.sanity.frozen frozen, s.sizes.frozen frozen,
      s.merkle.frozen frozen, s.sigOps.frozen frozen, s.header.frozen frozen,
      s.work.frozen frozen, s.time.frozen frozen⟩
    block := (process_linked small').frozen code
    hash := hash_
    orphans := nofun }
  have sum : (B.txs.val.map Tx.strippedSize).sum ≤ 6000 := by
    have := B.strippedSize_le_size
    rw [block_strippedSize] at this
    omega
  refine leads_processBlock (k := 1) (hs := []) (j := 0) (n := 1) (most := 0x4800000) libs given'
    processed_box.math processCode (depth := 0x1000 + 1592) le_rfl
    (by exact show 0 + 1080 ≤ 0x1000 + 1592 by decide) (Nat.zero_le _) start ?able call.args
    (here (k := 124) (n := 24) (by decide) (by decide) (by decide))
    (far_off (n := 968) (by decide) (by region)) state held ?store ?offs ?clear ?beside
    new'.box new'.boxes ?cells ?caches new'.size ?shown ?lends ?first ?context
    (show 0 < 2 ^ 27 by decide) (fun _ _ _ h => nomatch h) free u10 u11 (by rw [u12]; rfl)
    start.link start.thread le_rfl ?cost ?cheap
  case offs =>
    intro r mem
    obtain rfl := List.mem_singleton.mp mem
    exact far_off (n := 968) (by decide) pool_
  case clear =>
    intro r mem
    obtain rfl := List.mem_singleton.mp mem
    simp only [joinStore, BestStore.ranges, List.cons_append, List.nil_append, Away,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals region
  case beside =>
    intro r mem r' mem'
    obtain rfl := List.mem_singleton.mp mem'
    simp only [List.append_nil, List.mem_append] at mem
    rcases mem with mem | mem
    · intro x hit hit'
      obtain ⟨q, one, part⟩ := pool_ _ (.head _)
      obtain rfl := List.mem_singleton.mp one
      exact (clear r mem).2 x (part x hit') hit
    · revert r
      simp only [joinMap, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨by region, by region⟩
  case lends =>
    intro S' e
    exact lends known ((show HashIn (S.keep m' joinInputs) (D.hashOf 0x0f8002b0#64)
      B.header.hash by
        rw [show D.hashOf 0x0f8002b0#64 = 0x0f800318#64 from place]
        exact hash).extend e)
  case context =>
    intro bs k
    rw [link] at k
    obtain rfl := k.unique (link ▸ parent)
    exact ⟨by rw [link, node]; exact context, by decide⟩
  case cost =>
    intro i' le j' le' bs k
    obtain rfl := k.unique parent
    exact process_cheap count small le le'
  case cheap =>
    have sane := sanity_cheap (D := D) count scripts sum
    have fee : (program (processServe D)).fee = 0x10000 := rfl
    have cost : (ledger D).cost 1 = 16 := rfl
    have pool : orphanPool.cost = 0 := rfl
    omega
  case able =>
    intro r mem
    refine able r (fun r' one => ?_) ?_
    · obtain rfl := List.mem_singleton.mp one
      exact uses _ mem
    · rcases split r mem with mem | mem | rfl
      · intro r' mem' x hit hit'
        obtain ⟨q, one, part⟩ := inner r' mem'
        obtain rfl := List.mem_singleton.mp one
        exact (clear r mem).2 x (part x hit') hit
      · clear * - mem
        revert r
        delta joinInputs
        simp only [joinMap, joinStore, BestStore.ranges, List.cons_append, List.nil_append,
          List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        repeat' apply And.intro
        all_goals region
      · delta joinInputs
        simp only [Away, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true]
        repeat' apply And.intro
        all_goals region
  case store =>
    have cover : ∀ r ∈ boxCells bxs ++ [], ∀ l : List (Word × Nat),
        Covered l [(0x0f800000#64, 968)] → Away r l := fun r mem l sub r' mem' x hit hit' => by
      obtain ⟨q, one, part⟩ := sub r' mem'
      obtain rfl := List.mem_singleton.mp one
      exact (clear r (by simpa using mem)).2 x (part x hit') hit
    exact {
      off := List.forall_mem_cons.mpr ⟨far_off (n := 824) (by decide) (by region), fun r mem =>
        call.off r (by simpa using mem)⟩
      far := fun r mem => cover r mem _ fun r' mem' => page_ r' (List.mem_append_left _ mem')
      far' := fun r mem => cover r mem _ fun r' mem' => page_ r' (List.mem_append_right _ mem')
      pairs := pairs
      away := fun _ _ => away_nil }
  case caches =>
    exact caches_same call.caches (fun r mem x hit => writes x (outside_iff.mpr fun s one at_ => by
      obtain rfl := List.mem_singleton.mp one
      exact (clear r mem).2 x at_ hit)) (fun _ => id) fun _ mem => nomatch mem
  case cells =>
    exact ⟨here (k := 0x2b8) (n := 64) (by decide) (by decide) (by decide), .inl cells.1,
      .inl cells.2.1, .inl (.inl cells.2.2.1), cells.2.2.2⟩
  case shown =>
    rw [data]
    exact shown_prefix box.msg.shown (by decide) rfl
  case first =>
    intro h l eq
    rcases genesisTree_cases (headerParams D.pow D.params) B.header.hash with ⟨at_, -⟩ | ⟨-, none⟩
    · exact absurd at_ new
    · exact nomatch none.symm.trans eq

end BtcLean.Impl.ISA.RV64.Chain.Model
