import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockAccept
import BtcLean.Impl.ISA.RV64.Chain.Model.CoinProgram
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsBoxed
import BtcLean.Impl.ISA.RV64.Chain.Model.JoinGiven
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsBlockContext

/-!
  # btcd's maybeAcceptBlock runs in a simple program

  The best chain only has the genesis block, and the new block comes behind it.

  Checked claims:
  * `runs_blockAccept`: all assumptions of the theorem about maybeAcceptBlock hold together,
    whatever the new block is and whether checkConnectBlock accepts it. The function returns.
    It refuses the block, or the block joins the index.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go Wide

variable {D : Ledger} {B : BtcLean.Block}

/-- The parameters of the network, which are the other inputs. -/
abbrev joinParams (D : Ledger) (B : BtcLean.Block) : List (BitVec 8) :=
  paramsBytes (restAt 0 B) D.pow (headerParams D.pow D.params).version

/-- No two of the separate ranges meet. -/
theorem separate_pairs {rs l : List (Word × Nat)} (h : Separate rs l) :
    rs.Pairwise Apart := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    exact List.pairwise_cons.mpr ⟨fun r' mem => h.1 r' (List.mem_append_left _ mem), ih h.2⟩

/-- The library calls take less than 128 MiB. -/
private theorem join_cheap (count : B.txs.val.length ≤ 50)
    (small : D.params.genesis.size + B.size ≤ 6000) {j : Nat} (le : j ≤ 1 + 2 * B.size) :
    joinCost (coined D) indexMaps (ledger D) B 1 1 0 [] [] j ≤ 0x8000000 := by
  have some := (spendCount_le B).trans (Block.strippedSize_le_size B)
  have sum : (B.txs.val.map Tx.strippedSize).sum ≤ 0x100000 := by
    have := B.strippedSize_le_size
    rw [block_strippedSize] at this
    omega
  have checks : witnessCost (coined D) B.txs.val ≤ 0x4000000 := witnessCost_le count sum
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
  have fee : (coined D).fee = 0x10000 := rfl
  have total (n : Nat) : indexMaps.total n = 48 := rfl
  simp only [cost, fee, total]
  omega

/-- maybeAcceptBlock returns in this program. The assumptions about the blocks are those that the
caller of the function has checked, besides their sizes. -/
theorem runs_blockAccept (D : Ledger) (B : BtcLean.Block) (place : D.place = 0x0f800318#64)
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
    (count : B.txs.val.length ≤ 50) (small : D.params.genesis.size + B.size ≤ 6000)
    (fits : (boxedInput 0 B (joinParams D B)).length ≤ 0x100000) :
    ∃ (S : Given) (u : Nat → Word) (m : Memory) (bxs : List Word)
      (f : List (BitVec 8) → Word),
      BlocksAt (coined D) indexMaps (ledger D) S m 0x0f800000#64 0x0f800200#64 0x0f800240#64
        joinStore 0x0f800100#64 (joinCoins D) (fun _ => 3#64) f
        (genesisTree (headerParams D.pow D.params)) joinMap 1 ∧
      NewBlock (coined D) (ledger D) S (joinCoins D).stored (u 11) bxs B ∧
      Leads (coined D).p (coined D).lib ⟨btcdRV64BlockAcceptBase, u, m⟩
        (Returned (coined D) ⟨btcdRV64BlockAcceptBase, u, m⟩
          (joinRanges u 0x0f800000#64 0x0f800200#64 0x0f800240#64 (u 11) ++
            (boxCells bxs ++ [] ++ joinMap ++ joinStore.ranges)) 0x8000000
          (BlockAnswer (coined D) indexMaps (ledger D) S m
            ([(u 11 + 8#64, 64)] ++ (boxCells bxs ++ [] ++ joinMap ++ joinStore.ranges))
            0x0f800000#64 0x0f800200#64 0x0f800240#64 (u 11) joinStore 0x0f800100#64 (joinCoins D)
            (fun _ => 3#64) f (genesisTree (headerParams D.pow D.params)) joinMap 1 B []
            (fun _ _ => true) (· = .none))) := by
  have even := restAt_even 0 B
  obtain ⟨S, u, bxs, args, call⟩ := exists_boxed_in (coined_box (D := D)) B 0 (by decide)
    (joinParams D B) (by omega) fits
    (fun k => if k = 10 then 0x0f800000#64 else if k = 11 then 0x0f8002b0#64 else 0#64)
    (spill := 24) (depth := 1456 + 136) (cost := 0x8000000) (by decide) (by decide) (by decide)
  have u10 := args 10 (by decide) (by decide) (by decide)
  have u11 := args 11 (by decide) (by decide) (by decide)
  have u12 := args 12 (by decide) (by decide) (by decide)
  simp only [reduceIte, Nat.reduceEqDiff] at u10 u11 u12
  have box := call.box
  have width := B.txs.2
  obtain ⟨m', page, frozen, rest, build⟩ := call.paged
    (bytes := joinPage (restAt 0 B) D.pow D.params.genesis.header (S.data 0x0f001000#64).toNat
      (S.data (0x0f001000#64 + 72#64)).toNat B.txs.val.length B.header.hash 1 0xc0000000)
    joinPage_length (by decide)
  have low : restAt 0 B < 2 ^ 63 := by
    have := boxedInput_length 0 B (joinParams D B)
    omega
  obtain ⟨message, cells, txs, slice, complete, hash⟩ := page.joinBox S
    ⟨BitVec.isLt _, BitVec.isLt _, by omega⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at message txs
  have sep := (call.page 824 (by decide)).separate
  have clear : ∀ r ∈ boxCells bxs, Apart (u 2 + 8#64, 24) r ∧ Apart (0x0f800000#64, 824) r :=
    fun r mem => ⟨sep.1 r (by simp [mem]), sep.2.1 r (by simp [mem])⟩
  have far : Apart (u 2 + 8#64, 24) (0x0f800000#64, 824) := sep.1 _ (by simp)
  have pairs : (boxCells bxs).Pairwise Apart := separate_pairs sep.2.2
  have writes : Changes [(0x0f800000#64, 824)] S.start m' := rest
  have mine : Covered (joinRanges u 0x0f800000#64 0x0f800200#64 0x0f800240#64 0x0f8002b0#64)
      [(u 2 + 8#64, 24), (0x0f800000#64, 824)] := by
    delta joinRanges
    region
  have page_ : Covered (joinMap ++ joinStore.ranges) [(0x0f800000#64, 824)] := by
    simp only [joinMap, joinStore, BestStore.ranges, List.cons_append, List.nil_append]
    region
  have inner : Covered joinInputs [(0x0f800000#64, 824)] := by
    delta joinInputs
    region
  have uses : Covered (boxCells bxs ++ [] ++ joinMap ++ joinStore.ranges)
      ([(u 2 + 8#64, 24), (0x0f800000#64, 824)] ++ boxCells bxs) := fun r mem => by
    simp only [List.append_nil, List.append_assoc] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨r, List.mem_append_right _ mem, .refl⟩
    · obtain ⟨q, one, part⟩ := page_ r mem
      exact ⟨q, List.mem_append_left _ (.tail _ one), part⟩
  have apart : Separate (joinRanges u 0x0f800000#64 0x0f800200#64 0x0f800240#64 0x0f8002b0#64)
      (boxCells bxs ++ [] ++ joinMap ++ joinStore.ranges) := by
    refine separate_of ?_ fun r mem => ?_
    · delta joinRanges holdRanges
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true, List.Pairwise.nil]
      repeat' apply And.intro
      all_goals region
    · have rest : Away r (joinMap ++ joinStore.ranges) := by
        revert r
        delta joinRanges holdRanges
        simp only [joinMap, joinStore, BestStore.ranges, List.cons_append, List.nil_append,
          List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        repeat' apply And.intro
        all_goals region
      intro r' mem'
      simp only [List.append_nil, List.append_assoc] at mem'
      rcases List.mem_append.mp mem' with mem' | mem'
      · obtain ⟨q, one, part⟩ := mine r mem
        have := clear r' mem'
        rcases List.mem_pair.mp one with rfl | rfl
        · exact fun x hit => this.1 x (part x hit)
        · exact fun x hit => this.2 x (part x hit)
      · exact rest r' mem'
  have away : ∀ r ∈ joinRanges u 0x0f800000#64 0x0f800200#64 0x0f800240#64 0x0f8002b0#64,
      Away r joinInputs := by
    delta joinRanges holdRanges joinInputs
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals region
  obtain ⟨start, ext, able⟩ := build joinInputs _ _ inner (covered_front mine) uses apart away
  obtain ⟨node, state⟩ := join_blocks (serve := coinServe D) (S := S) page root valid fixed
  obtain ⟨bytes, small', extend, code₀⟩ := call.base
  have more : Extend (given (parts bytes)) (S.keep m' joinInputs) := fun x own => by
    obtain ⟨own', eq⟩ := extend x own
    exact ⟨ext.sub x own', (ext.same x own').trans eq⟩
  have code : Frozen access (first (parts bytes)) m' := code₀.trans frozen
  have accept := (accept_linked small').frozen code
  have best := (best_linked small').frozen code
  obtain ⟨rt, big, blocks, lib, coins, undo⟩ := coined_library (D := D) (b := 0x0f800000#64)
  have libs : BestLibs (coined D) indexMaps (ledger D) 0x0f800000#64 0x34beb0#64 0x34bfc0#64 :=
    ⟨rt, big, blocks, lib, coins, undo, coined_save, id, fun _ _ _ => trivial, limit⟩
  have given_ := join_given (V := indexMaps) (serve := coinServe D) rfl rfl small' more page low
    usable (by decide) (by decide)
  have here {k n al : Nat} (step : k % al = 0) (fit : 8 % al = 0) (le : k + n ≤ 0x1000) :
      Owned access.readable access.writable al (BitVec.ofNat 64 (0x0f800000 + k), n) :=
    far_owned step fit le
  obtain ⟨-, -, -, -, lock, -, word, word'⟩ := page.joinChain low usable.small (by decide)
    (by decide)
  have data : (S.keep m' joinInputs).data 0x0f8002b0#64 = S.data 0x0f001000#64 := message
  have data' : (S.keep m' joinInputs).data (0x0f8002b0#64 + 72#64) =
      S.data (0x0f001000#64 + 72#64) := txs
  have new' : NewBlock (coined D) (ledger D) (S.keep m' joinInputs) (joinCoins D).stored
      0x0f8002b0#64 bxs B := {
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
  refine ⟨S.keep m' joinInputs, u, m', bxs, _, state, u11 ▸ new', ?_⟩
  rw [u11]
  have parent : KnownAt (coined D) (ledger D) (S.keep m' joinInputs) joinStore.status
      (joinCoins D).stored (valueIn m' [0x0f800280#64] (hashKey (firstHash (ledger D))))
      (valueIn m' [0x0f800280#64] (hashKey B.header.prevBlockHash)) [] := by
    rw [link, show firstHash (ledger D) = D.params.genesis.header.hash from rfl, node]
    have := state.choice.tip
    rwa [show firstHash (ledger D) = D.params.genesis.header.hash from rfl, node] at this
  have context := join_context (serve := coinServe D) rfl call.contextLibs call.logger call.null
    ext page low even usable call.rest heights positive bounds valid fixed one two
    (by decide) (by decide)
  have a := call.contextCode
  refine leads_blockAccept (k := 1) (hs := []) (j := 0) libs given_ coined_box.math
    coined_box.hashes (more.globals (globals_loaded small'))
    (Constant.extend (storeClosureType_loaded small') more)
    ⟨best, (jumps_linked small').frozen code, (lock_linked small').frozen code,
      (index_linked small').frozen code, (view_linked small').frozen code,
      connect_parts best accept, switch_parts best accept, verify_parts best, nofun⟩
    ⟨a.jumps.frozen frozen, a.work.frozen frozen, a.header.frozen frozen, a.context.frozen frozen,
      a.points.frozen frozen, a.time.frozen frozen, a.block.frozen frozen, a.witness.frozen frozen,
      a.merkle.frozen frozen, a.sizes.frozen frozen⟩ ((process_linked small').frozen code)
    (depth := 0x1000 + 1456) le_rfl (by exact show 0 + 944 ≤ 0x1000 + 1456 by decide) start ?able
    call.args (here (k := 124) (n := 24) (by decide) (by decide) (by decide))
    (here (k := 0x2b8) (n := 64) (by decide) (by decide) (by decide))
    (far_off (n := 824) (by decide) (by region)) state parent (by rw [link, node]; exact context)
    word word' new' (lends known (by
      rw [show D.hashOf 0x0f8002b0#64 = 0x0f800318#64 from place]
      exact hash)) ?store ?caches ?cells ?shown ?first
    (show 0 + 1 < 2 ^ 27 by decide) (show 0 < 2 ^ 27 by decide) lock u10 u11
    (by rw [u12]; rfl) fun j le => join_cheap count small le
  case able =>
    intro r mem
    refine able r (fun r' one => ?_) ?_
    · obtain rfl := List.mem_singleton.mp one
      exact uses _ mem
    · simp only [List.append_nil, List.append_assoc] at mem
      rcases List.mem_append.mp mem with mem | mem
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
  case store =>
    have cover : ∀ r ∈ boxCells bxs ++ [], ∀ l : List (Word × Nat),
        Covered l [(0x0f800000#64, 824)] → Away r l := fun r mem l sub r' mem' x hit hit' => by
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
