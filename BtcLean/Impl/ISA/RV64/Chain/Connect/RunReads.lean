import BtcLean.Impl.ISA.RV64.Chain.Connect.CellLoop
import BtcLean.Impl.ISA.RV64.Chain.Connect.CellRegs
import BtcLean.Impl.ISA.RV64.Chain.Connect.LiteralLast
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinWord
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashNext

/-!
# The heights of the spent coins in the loop of `ConnectBlock`

Checked claims:

* `runRead`: one round of the loop over the inputs stores the height of one coin.
* `runReads`: the loop stores the heights of all coins that the transaction spends.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a b : Word} {C : ConnectContext} {K F F' : List (Word × Nat)}
  {coins : UtxoSet} {o : RunOwn} {spent i j fees cost total : Nat} {txs : List Tx} {tx : Tx}
  {spends : List Coin} {e : Word × BlockHeader} {rest : Branch} {m heap : Memory}

/-- A height fits in a cell. -/
private theorem low_height {n : Nat} (small : n < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The next index. -/
private theorem step_word (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ofNat_add]

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem runRead (access : AccessesCoins V lib m) (site : RunSite p lib r C K txs e rest b m)
    (fit : TxFit tx) (plain : ¬tx.Coinbase) (found : tx.inputCoins? coins = some spends)
    (lt : j < tx.body.inputs.val.length) (object : TxAt p a tx heap)
    (all : ∃ k, V.room (r 14) m (k + total))
    (few : spent + tx.body.inputs.val.length * V.cost ≤ total) (regs : CellRegs r heap a j u)
    (loop : CellLoop V lib cell r C K F m a i cost fees coins spent o spends j u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2158#64, u, heap⟩ fun t =>
      TxAt p a tx t.mem ∧
      CellLoop V lib cell r C K F m a i cost fees coins spent o spends (j + 1) t.regs t.mem ∧
        if j + 1 < tx.body.inputs.val.length then
          t.pc = coreRV64ConnectBlockBase + 2158#64 ∧ CellRegs r t.mem a (j + 1) t.regs
        else t.pc = coreRV64ConnectBlockBase + 2226#64 := by
  have stack := site.stack
  obtain ⟨u18, state, cells, F', now⟩ := loop
  obtain ⟨u11, u19, u20, u25, u27, slot⟩ := regs
  obtain ⟨⟨listShown, listFixed⟩, start, first, last, room, rows⟩ := id object.inputs
  rw [first] at u11
  have count := fit.many
  unfold largeLimit at count
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 2174#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 14 := by subst regs'; rv_fact
  have w11 : w 11 = start + BitVec.ofNat 64 (104 * j) := by subst regs'; rv_fact
  have same : Keeps [2, 8, 9, 18, 19, 20, 21, 24, 25, 26, 3, 4] w u := by subst regs'; rv_keeps
  have w27 : w 27 = r 2 - 488#64 := by subst regs'; rv_fact
  clear regs'
  have mine : H.Owned heap (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
  have away : ∀ f ∈ F', Apart f (r 2 - 68656#64, 65536) := fun f mem =>
    (now.memory.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right (by region)
  have most : (j + 1) * V.cost ≤ tx.body.inputs.val.length * V.cost := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at most
  have below : w 2 - 65536#64 = r 2 - 68656#64 := by rw [w2, BitVec.sub_sub]; rfl
  have row := rows.at lt
  have fixed := row.record.fixed
  have call : CoinSite V 65536 w coins F' tx.body.inputs.val[j].prevout heap := {
    link := by rw [w1]; decide
    stack := by rw [below]; region
    taken := by rw [below]; exact taken_part mine (by region)
    off := by rw [below]; exact away
    view := w10 ▸ now.memory.over.view
    point := by rw [w11]; exact row.point
    still := .inl (by rw [w11]; exact fun x hit => fixed x (Part.head (by decide) x hit))
    room := by rw [w10]; exact now.memory.over.room all (by omega) }
  refine leads_access access now.memory.over.same call now.saved.host.keep ?_
  intro q out F'' q2 kept' still step grown view shown
  rw [w1]
  rw [below, w10] at step
  rw [w10] at view
  have parts : ∀ z ∈ [(r 2 - 68656#64, 65536)], (∃ y ∈ connectScratch r, Part z y) ∨
      ∃ y ∈ K, Part z y := List.forall_mem_singleton.mpr (.inl (scratch_calls (by region)))
  have copy {x : Word} {n : Nat} (part : Part (x, n) (r 2 - 1051696#64, 1051696))
      (off : Apart (r 2 - 68656#64, 65536) (x, n)) : Copy heap out x x n :=
    step.copy (taken_part mine part) (List.forall_mem_append.mpr ⟨fun f mem =>
      (now.memory.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right part,
      List.forall_mem_singleton.mpr off⟩)
  have object' := copy (x := r 2 - 496#64) (n := 72) (by region) (by region)
  have slot' := copy (x := r 2 - 3088#64) (n := 8) (by region) (by region)
  have block : Copy heap out o.heights o.heights (4 * o.room) :=
    step.copy (now.memory.mine _ (.head _)) (List.forall_mem_append.mpr ⟨fun f mem =>
      now.memory.over.gap _ (.head _) f mem, List.forall_mem_singleton.mpr
        ((now.memory.over.away _ (.head _) _ (List.mem_append_right _ (.head _))).mono_right
          (by region)).symm⟩)
  have fit' := now.memory.heights.fit
  have size : spends.length = tx.body.inputs.val.length := by
    rw [Tx.inputCoins?, ite_eq_right plain, Tx.spentCoins?_eq_some_iff] at found
    exact found.length_eq.symm
  have kept₁ : Keeps runKept w u := fun k mem => same k (by revert k; decide)
  replace now := now.call site.off step still grown view parts (w := q) fun k mem =>
    (kept_call q2 kept' k mem).trans (kept₁ k mem)
  rw [Nat.add_assoc, ← Nat.succ_mul] at now
  replace mine : H.Owned out (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
  replace state := state.copied object' (taken_part mine txState_part)
  replace cells := cells.copied (n := o.room) block (by omega)
  replace slot : readLE out (r 2 - 3088#64) 8 = r 2 - 456#64 := by rv_fact
  replace first := (object.inputs.header.first still 8 (by decide)).trans first
  replace object := object.frozen still
  have q18 : q 18 = BitVec.ofNat 64 j := by rv_fact
  have q19 : q 19 = BitVec.ofNat 64 (104 * j) := by rv_fact
  have q20 : q 20 = 2147483647#64 := by rv_fact
  have q25 : q 25 = r 2 - 4208#64 := by rv_fact
  have q27 : q 27 = r 2 - 488#64 := by rv_fact
  clear call copy object' slot' block away most below step grown view parts kept' same kept₁ q2 w1
    w2 w10 w11 w27 u11 u18 u19 u20 u25 u27 u2 u8 u9 u21 u24 u26 kept code' still rows row fixed last
    listShown listFixed
  obtain ⟨⟨listShown, listFixed⟩, start', first', last, -, -⟩ := id object.inputs
  obtain rfl : start' = start := first'.symm.trans first
  obtain ⟨⟨perInput, perInputFixed, inverse⟩, -, -⟩ :=
    (site.inverses.frozen now.memory.over.same).words
  obtain ⟨coin, coinAt, lookup⟩ := found_coin found plain lt
  rw [lookup] at shown
  obtain ⟨-, script, shows, -⟩ := shown
  have object' := shows.object
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have begin_ := now.memory.heights.first
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  rv_run code' 404
  rw [code_height shows.origin shows.high, cells_size, add_sub_cancel_word, count_rows (k := 13)
    (i := 5675921253449092805) (n := tx.body.inputs.val.length) (by decide) (by omega)]
  have own := now.memory.heights.cell (i := j) (by omega)
  have small := now.memory.heights.small
  unfold largeLimit at small
  have high := shows.high
  have bound : (1 : Nat) ≤ 2 := by decide
  rv_run code' 420
  have cellAt : (heightsOf spends)[j]? = some coin.provenance.height := by
    rw [List.getElem?_map, coinAt]
    rfl
  refine leads_pause (known := fun next =>
    Changes [(o.heights + BitVec.ofNat 64 (4 * j), 4)] out next ∧
      readLE next (o.heights + BitVec.ofNat 64 (4 * j)) 4 =
        BitVec.ofNat 64 coin.provenance.height ∧ TxAt p a tx next)
    ⟨by region, by rv_simp; exact low_height high, object⟩ ?_
  clear object u2 u8 u9 u21 u24 u26 kept
  rintro next ⟨stores, value, object⟩
  replace now := (now.cell_stored (by omega) stores).1
  have far : Apart (o.heights + BitVec.ofNat 64 (4 * j), 4) (r 2 - 1051696#64, 1051696) :=
    (now.memory.over.away _ (.head _) _ (List.mem_append_right _ (.head _))).mono
      (part_slice (by omega))
  have keep {x : Word} {n : Nat} (part : Part (x, n) (r 2 - 1051696#64, 1051696)) :
      Copy out next x x n :=
    changes_copy stores (List.forall_mem_singleton.mpr (far.mono_right part))
  have object' := keep (x := r 2 - 496#64) (n := 72) (by region)
  have slot' := keep (x := r 2 - 3088#64) (n := 8) (by region)
  replace state := state.copied object' (taken_part (now.memory.over.mine _ (.head _)) txState_part)
  replace cells := cells.next (by omega) stores fun x at_ => by
    obtain rfl := Option.some.inj (cellAt.symm.trans at_)
    exact value
  replace slot : readLE next (r 2 - 3088#64) 8 = r 2 - 456#64 := by rv_fact
  rw [step_word, toNat_small (by omega), toNat_small (by omega)]
  refine .done ⟨object, ⟨by rv_fact, state, cells, F'', now.turn (now.regs.after ?_)⟩, ?_⟩
  · rv_keeps
  split
  · refine ⟨rfl, ?_⟩
    constructor
    case slot => exact slot
    all_goals rv_fact
  · rfl

/-- The rounds from the input `j` on. -/
private theorem runRounds (access : AccessesCoins V lib m)
    (site : RunSite p lib r C K txs e rest b m) (fit : TxFit tx) (plain : ¬tx.Coinbase)
    (found : tx.inputCoins? coins = some spends) (all : ∃ k, V.room (r 14) m (k + total))
    (few : spent + tx.body.inputs.val.length * V.cost ≤ total) (k : Nat) :
    ∀ {j : Nat} {u : Nat → Word} {heap : Memory}, j + (k + 1) = tx.body.inputs.val.length →
      TxAt p a tx heap → CellRegs r heap a j u →
      CellLoop V lib cell r C K F m a i cost fees coins spent o spends j u heap →
      Leads p lib ⟨coreRV64ConnectBlockBase + 2158#64, u, heap⟩ fun t =>
        t.pc = coreRV64ConnectBlockBase + 2226#64 ∧ TxAt p a tx t.mem ∧
          CellLoop V lib cell r C K F m a i cost fees coins spent o spends
            tx.body.inputs.val.length t.regs t.mem := by
  induction k with
  | zero =>
    intro j u heap last object regs loop
    refine (runRead access site fit plain found (by omega) object all few regs loop).bind ?_
    rintro ⟨pc, w, out⟩ ⟨object, loop, next⟩
    rw [ite_eq_right (by omega)] at next
    exact .done ⟨next, object, last ▸ loop⟩
  | succ k rounds =>
    intro j u heap last object regs loop
    refine (runRead access site fit plain found (by omega) object all few regs loop).bind ?_
    rintro ⟨pc, w, out⟩ ⟨object, loop, next⟩
    rw [ite_eq_left (by omega)] at next
    obtain ⟨rfl, regs⟩ := next
    exact rounds (by omega) object regs loop

set_option maxRecDepth 65536 in
/-- The function stores the heights of all coins that the transaction spends. -/
theorem runReads (access : AccessesCoins V lib m) (site : RunSite p lib r C K txs e rest b m)
    (fit : TxFit tx) (plain : ¬tx.Coinbase) (found : tx.inputCoins? coins = some spends)
    (object : TxAt p a tx heap) (all : ∃ k, V.room (r 14) m (k + total))
    (few : spent + tx.body.inputs.val.length * V.cost ≤ total)
    (u11 : u 11 = readLE heap a 8) (u13 : u 13 = readLE heap (a + 8#64) 8)
    (state : EmptyState p H (txState r) heap)
    (now : RunState V lib cell r C K F m a i cost fees coins spent F' o spends.length u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2110#64, u, heap⟩ fun t =>
      t.pc = coreRV64ConnectBlockBase + 2226#64 ∧ TxAt p a tx t.mem ∧
        CellLoop V lib cell r C K F m a i cost fees coins spent o spends
          tx.body.inputs.val.length t.regs t.mem := by
  have stack := site.stack
  obtain ⟨⟨listShown, listFixed⟩, start, first, last, room, rows⟩ := id object.inputs
  rw [first] at u11
  rw [last] at u13
  have count := fit.many
  unfold largeLimit at count
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  rv_run code' 348
  have cells : CellsHold o.heights (heightsOf spends) 0 heap := fun _ lt => absurd lt (by omega)
  refine leads_branch (fun none => ?_) fun some => ?_
  · have empty : tx.body.inputs.val.length = 0 := by
      have := congrArg BitVec.toNat (self_add none)
      rw [toNat_small (by omega)] at this
      exact by simpa using this
    rw [empty]
    refine .done ⟨rfl, object, rfl, state, cells, F', ?_⟩
    rw [Nat.zero_mul]
    exact now.turn (now.regs.after (by clear u2 u8 u9 u21 u24 u26 kept; rv_keeps))
  have pos : 0 < tx.body.inputs.val.length := Nat.pos_of_ne_zero fun none => some (by
    rw [none]
    exact (BitVec.add_zero start).symm)
  rv_run code' 348
  refine leads_pause (known := fun mid => Changes [(r 2 - 3088#64, 8)] heap mid ∧
    readLE mid (r 2 - 3088#64) 8 = r 2 - 456#64 ∧ TxAt p a tx mid ∧ readLE mid a 8 = start)
      ⟨by region, by rv_fact, object, by rv_fact⟩ ?_
  clear u2 u8 u9 u21 u24 u26 kept object rows listShown listFixed first last
  rintro mid ⟨stores, slot, object, first⟩
  have copy : Copy heap mid (txState r) (txState r) 72 := changes_copy stores
    (List.forall_mem_singleton.mpr (show Apart _ (r 2 - 496#64, 72) by region))
  replace now := now.stores site.off stores
    (changes_frozen stores (by simpa using by region))
    (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), by region⟩) fun _ _ => rfl
  replace state := state.copied copy (taken_part (now.memory.over.mine _ (.head _)) txState_part)
  obtain ⟨k, size⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp pos)
  refine runRounds (j := 0) access site fit plain found all few k (by omega) object ?_ ?_
  · constructor
    case slot => exact slot
    all_goals rv_fact
  · refine ⟨by rv_fact, state, fun _ lt => absurd lt (by omega), F', ?_⟩
    rw [Nat.zero_mul]
    exact now.turn (now.regs.after (by rv_keeps))

end BtcLean.Impl.ISA.RV64.Chain
