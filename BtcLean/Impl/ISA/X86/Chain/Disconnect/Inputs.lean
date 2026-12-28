import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.X86.Chain.Disconnect.ApplyTxInUndo
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Locals
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Stores

/-!
# The loop over the inputs

The loop puts the coins that one transaction has spent back into the view, the last input
first.

Checked claims:

* `leads_restoreInputs`: after the loop the view has these coins again, and the result is still
  clean.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (InputAt OutPointAt Since Spread Spells TempCoin Through TxAt
  Unused changes_frozen coinBlock coinCode copy_slice fixed_copy mem_block part_slice putCoin
  slice_apart taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The state in the loop over the inputs of the transaction at `t`. Its undo data is in the
row at `row`. The loop over the transactions has its counters in `w16` and `w24`. -/
structure InState (r : Nat → Word) (t row w16 w24 : Word) (u : Nat → Word) (m : Memory) :
    Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 456#64
  /-- The frame pointer. -/
  u5 : u 5 = r 4 - 8#64
  /-- The transaction. -/
  u12 : u 12 = t
  /-- The result so far is clean. -/
  u13 : (u 13).setWidth 8 = 1#8
  /-- The factor that divides by five. -/
  u14 : u 14 = 14757395258967641293#64
  /-- The row of the undo data. -/
  u15 : u 15 = row
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The offset of the transaction. -/
  outer : readLE m (r 4 - 416#64) 8 = w16
  /-- The offset of its undo data. -/
  offset : readLE m (r 4 - 448#64) 8 = w24

/-- The result stays clean when no coin was there. -/
private theorem still_clean (a b : Word) (clean : a.setWidth 8 = 1#8)
    (none : b.setWidth 32 = 0#32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 a &&& BitVec.setWidth 32
      (blend 8 b (if BitVec.setWidth 32 b = 1#32 then 0#8 else 1#8)))).setWidth 8 = 1#8 := by
  rw [none, ite_eq_right (by decide : ¬(0#32 : BitVec 32) = 1#32)]
  unfold blend
  bv_decide

/-- A step back by the size of a record. -/
private theorem back_one {size j : Nat} {c : Word} (cancel : BitVec.ofNat 64 size + c = 0#64)
    (positive : 0 < j) :
    BitVec.ofNat 64 (size * j) + c = BitVec.ofNat 64 (size * (j - 1)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, cancel,
    BitVec.add_zero]

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs v t w16 w24 block index ub : Word} {r : Nat → Word} {cap total k : Nat}
  {F₀ : List (Word × Nat)} {prev : UtxoSet} {tx : Tx} {rows : List UndoRow}
  {m₀ m₁ : Memory} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The round of the input `j`. -/
theorem leads_restoreInput (host : Host p lib fs) (code : Linked p CoreDisconnectAMD64.image m₀)
    (coinsCode : Linked p CoreCoinsAMD64.image m₀) (fetch : FetchesCoins V lib fs m₀)
    (add : AddsCoins V lib fs m₀) (ground : Ground p H r F₀ m₀) (object : TxAt (user p) t tx m₀)
    (was : UndoData p H (r 4 - 392#64) ub cap rows m₁)
    (new : ∀ g ∈ undoDataRanges ub cap rows, Unused H m₀ g) (ktx : k < rows.length)
    (arity : rows[k].coins.length = tx.body.inputs.val.length)
    (count : tx.body.inputs.val.length < 2 ^ 31) (nodup : tx.body.spends.Nodup)
    (gone : ∀ o ∈ tx.body.spends, o ∉ prev)
    (good : ∀ c ∈ rows[k].coins, c.1.isSpendable = true ∧ c.1.provenance.height ≠ 0)
    (room : ∃ q, V.room v m₀ (q + total)) {j c : Nat} {F : List (Word × Nat)} {u : Nat → Word}
    {f : Flags} {heap : Memory} (lt : j < tx.body.inputs.val.length)
    (walk : Walk V r v F₀ m₀ c F (prev.create
      ((tx.body.spends.zip (rows[k].coins.map Prod.fst)).drop (j + 1)).reverse) heap)
    (locals : Locals r fs block index v m₀ heap)
    (state : InState r t (ub + BitVec.ofNat 64 (24 * k)) w16 w24 u heap)
    (u0 : u 0 = rows[k].data) (u2 : u 2 = readLE m₀ t 8)
    (u3 : u 3 = BitVec.ofNat 64 (104 * j))
    (slot : readLE heap (r 4 - 400#64) 8 = BitVec.ofNat 64 (48 * j))
    (undo : UndoNow p H (r 4 - 392#64) ub cap rows F
      (fun k' j' => k' < k ∨ k' = k ∧ j' < j + 1) heap)
    (fits : c + (V.cost + V.cost) ≤ total)
    (more : 0 < j → ∀ q g mid F',
      Walk V r v F₀ m₀ (c + (V.cost + V.cost)) F'
        (prev.create ((tx.body.spends.zip (rows[k].coins.map Prod.fst)).drop j).reverse) mid →
      Locals r fs block index v m₀ mid →
      InState r t (ub + BitVec.ofNat 64 (24 * k)) w16 w24 q mid → q 0 = rows[k].data →
      q 2 = readLE m₀ t 8 → q 3 = BitVec.ofNat 64 (104 * (j - 1)) →
      readLE mid (r 4 - 400#64) 8 = BitVec.ofNat 64 (48 * (j - 1)) →
      UndoNow p H (r 4 - 392#64) ub cap rows F' (fun k' j' => k' < k ∨ k' = k ∧ j' < j) mid →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 1030#64, q, g, mid, fs⟩ post)
    (last : j = 0 → ∀ q g mid F',
      Walk V r v F₀ m₀ (c + (V.cost + V.cost)) F'
        (prev.create (tx.body.spends.zip (rows[k].coins.map Prod.fst)).reverse) mid →
      Locals r fs block index v m₀ mid →
      InState r t (ub + BitVec.ofNat 64 (24 * k)) w16 w24 q mid →
      UndoNow p H (r 4 - 392#64) ub cap rows F' (fun k' _ => k' < k) mid →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 1384#64, q, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 1030#64, u, f, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := (code.frozen walk.same) .disconnectBlock
  have df := state.df
  have u4 := state.u4
  have u5 := state.u5
  have u13 := state.u13
  have stack := ground.stack
  unfold disconnectStack at stack
  have top := ground.top
  have view := locals.view
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 464#64, 8)] heap mid ∧
    readLE mid (r 4 - 464#64) 8 = 4159263#64) ⟨by region, by x_fact⟩ ?_
  rintro mid ⟨stores, ret⟩
  have kept := walk.stored ground stores (by unfold disconnectStack; region) (by region) undo
    was new
  obtain ⟨walk', undo', same⟩ := kept
  have mine' := walk'.taken ground
  have away' := walk'.off ground
  have jlt : j < rows[k].coins.length := arity ▸ lt
  obtain ⟨vectorApart, rowsApart, rowApart, coinsApart⟩ := was.pieces
  have coinGood := good _ (List.getElem_mem jlt)
  have inUndo : ∀ g ∈ rows[k].ranges, g ∈ undoDataRanges ub cap rows := fun g mem =>
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨rows[k], List.getElem_mem ktx, mem⟩)
  have inRow : ∀ g ∈ coinBlock rows[k].coins[j].2 rows[k].coins[j].1, g ∈ rows[k].ranges :=
    fun g mem => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem jlt, mem⟩)
  have fresh : ∀ g ∈ undoDataRanges ub cap rows, Apart g (r 4 - 66072#64, 66080) := fun g mem =>
    Unused.apart (new g mem) ground.taken
  have rowFit := (was.coins _ (List.getElem_mem ktx)).fit
  have rowWrap := (was.coins _ (List.getElem_mem ktx)).wrap
  have rowMine : rows[k].ranges.head? = some (rows[k].data, 48 * rows[k].cap) := rfl
  have rowRange : (rows[k].data, 48 * rows[k].cap) ∈ rows[k].ranges := .head _
  have slotPart : Part (rows[k].data + BitVec.ofNat 64 (48 * j), 48)
      (rows[k].data, 48 * rows[k].cap) := part_slice (by omega)
  have object' := undo'.fresh k ktx j jlt (.inr ⟨rfl, by omega⟩)
  have now := object.frozen walk'.same
  obtain ⟨vb, first, -, -, records⟩ := now.inputs.rows
  have vbIs : vb = readLE m₀ t 8 := by
    refine first.symm.trans (read_copied (fixed_copy (p := user p) walk'.same
      (show Fixed (user p).writable (t, 8) from ?_)))
    have : Fixed (user p).writable (t, 24) := object.inputs.header.fixed
    region
  have record := records.at lt
  have prevoutIs : tx.body.inputs.val[j].prevout = tx.body.spends[j]'(by
      simpa [TxBody.spends] using lt) := by
    simp [TxBody.spends]
  have point : OutPointAt (user p) (vb + BitVec.ofNat 64 (104 * j))
      tx.body.inputs.val[j].prevout mid := by
    have recordShown : Shown (reads p) 8 (vb + BitVec.ofNat 64 (104 * j), 104) :=
      record.record.shown
    refine ⟨?_, record.txid, record.vout⟩
    have slice := recordShown.2.field 0 36 (by omega)
    rw [show vb + BitVec.ofNat 64 (104 * j) + BitVec.ofNat 64 0 = vb + BitVec.ofNat 64 (104 * j)
      from BitVec.add_zero _] at slice
    exact ⟨by have := recordShown.1; dsimp only at this ⊢; omega, slice⟩
  have pointFixed : Fixed (writes p) (vb + BitVec.ofNat 64 (104 * j), 36) := by
    have : Fixed (writes p) (vb + BitVec.ofNat 64 (104 * j), 104) := record.record.fixed
    region
  have roomy : ∃ q, V.room v mid (q + V.cost + V.cost) := by
    obtain ⟨q, here⟩ := room
    refine ⟨q + total - c - (V.cost + V.cost), walk'.through.room _ ?_⟩
    rwa [show q + total - c - (V.cost + V.cost) + V.cost + V.cost + c = q + total by omega]
  have small : rows[k].coins[j].1.output.scriptPubKey.code.val.length + 29 < 2 ^ 31 := by
    have spendable := coinGood.1
    have : ¬Script.maxScriptSize < rows[k].coins[j].1.output.scriptPubKey.code.val.length := by
      intro long
      simp [Coin.isSpendable, Script.isUnspendable, long] at spendable
    simp only [Script.maxScriptSize] at this
    omega
  have calleeApart : ∀ g ∈ rows[k].ranges, Apart g (r 4 - 66072#64, 65616) := fun g mem =>
    (fresh g (inUndo g mem)).mono_right (by region)
  have low : r 4 - 464#64 - 65608#64 = r 4 - 66072#64 := by rw [BitVec.sub_sub]; rfl
  have swap : BitVec.ofNat 64 (48 * j) + rows[k].data =
      rows[k].data + BitVec.ofNat 64 (48 * j) := BitVec.add_comm _ _
  refine leads_handed (leads_applyUndo (coin := rows[k].coins[j].1) (d := rows[k].coins[j].2)
    (o := tx.body.inputs.val[j].prevout)
    (coins := prev.create
      ((tx.body.spends.zip (rows[k].coins.map Prod.fst)).drop (j + 1)).reverse) (F := F)
    host code coinsCode fetch add walk'.same
    { link := ?link
      df := ?df
      stack := ?stack
      top := ?top
      taken := ?taken
      off := ?off
      view := ?view
      point := ?point
      still := ?still
      object := ?object
      apart := ?apart
      block := ?block
      small := small
      height := coinGood.2
      room := ?room }) keep ?_
  all_goals try simp only [↓readPut]
  all_goals try rw [show r 4 + 18446744073709551152#64 = r 4 - 464#64 by bv_omega]
  case df => x_fact
  case stack => rw [low]; region
  case top => region
  case taken => rw [low]; exact taken_part mine' (by region)
  case off => rw [low]; exact fun g mem => (away' g mem).mono_right (by region)
  case view => exact walk'.view
  case point => rw [← vbIs]; exact point
  case still => rw [← vbIs]; exact .inl pointFixed
  case object => rw [swap]; exact object'
  case apart =>
    rw [low, swap]
    refine List.forall_mem_append.mpr ⟨fun g mem => ?_, List.forall_mem_singleton.mpr
      (((calleeApart _ rowRange).mono slotPart).symm)⟩
    exact (undo'.off _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_, List.getElem_mem ktx, rfl⟩)) g mem).mono_right slotPart
  case block =>
    rw [low, swap]
    intro b mem
    refine List.forall_mem_append.mpr ⟨fun g inside =>
      undo'.scripts k ktx j jlt (.inr ⟨rfl, by omega⟩) b mem g inside, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(calleeApart b (inRow b mem)).symm,
      (rowApart _ (List.getElem_mem ktx) _ (List.getElem_mem jlt) b mem).mono slotPart⟩
  case room => exact roomy
  case link => rw [ret]; x_side
  intro q g after q4 kept df _ out frozen
  rw [low] at out
  rw [swap] at out
  obtain ⟨flag, step, F', spread, view', gone'⟩ := out
  have missing : (prev.create ((tx.body.spends.zip (rows[k].coins.map Prod.fst)).drop
      (j + 1)).reverse).lookup tx.body.inputs.val[j].prevout = none := by
    have at_ : j < tx.body.spends.length := by simpa [TxBody.spends] using lt
    have keys : (tx.body.spends.zip (rows[k].coins.map Prod.fst)).map Prod.fst =
        tx.body.spends := List.map_fst_zip (by simp [TxBody.spends, arity])
    rw [prevoutIs, UtxoSet.lookup_create_of_notMem, Finmap.lookup_eq_none]
    · exact gone _ (List.getElem_mem at_)
    rw [List.map_reverse, List.mem_reverse, List.map_drop, keys]
    intro inside
    have split := nodup
    rw [← List.take_append_drop (j + 1) tx.body.spends] at split
    refine (List.nodup_append.mp split).2.2 _ ?_ _ inside rfl
    exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  have grownView : putCoin (prev.create ((tx.body.spends.zip
        (rows[k].coins.map Prod.fst)).drop (j + 1)).reverse) tx.body.inputs.val[j].prevout
        rows[k].coins[j].1 =
      prev.create ((tx.body.spends.zip (rows[k].coins.map Prod.fst)).drop j).reverse := by
    have at_ : j < (tx.body.spends.zip (rows[k].coins.map Prod.fst)).length := by
      simp [TxBody.spends, arity, lt]
    have pair : (tx.body.spends.zip (rows[k].coins.map Prod.fst))[j] =
        (tx.body.inputs.val[j].prevout, rows[k].coins[j].1) := by
      simp [TxBody.spends]
    rw [putCoin, ite_eq_left coinGood.1, List.drop_eq_getElem_cons at_, List.reverse_cons, pair]
    unfold UtxoSet.create
    rw [List.foldl_append]
    rfl
  rw [grownView] at view'
  have newB : ∀ b ∈ coinBlock rows[k].coins[j].2 rows[k].coins[j].1, Unused H m₀ b :=
    fun b mem => new b (inUndo b (inRow b mem))
  have walked := walk'.absorb (B := coinBlock rows[k].coins[j].2 rows[k].coins[j].1) step newB
    spread view' frozen (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.inl (by unfold disconnectStack; region),
        .inr fun x hit => new _ (inUndo _ rowRange) x (slotPart x hit)⟩)
  have rowOf : ∀ k', ∀ lt' : k' < rows.length, ∀ g ∈ rows[k'].ranges,
      g ∈ undoDataRanges ub cap rows := fun k' lt' g mem =>
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem lt', mem⟩)
  have scriptOf : ∀ k', ∀ lt' : k' < rows.length, ∀ j', ∀ more' : j' < rows[k'].coins.length,
      ∀ g ∈ coinBlock rows[k'].coins[j'].2 rows[k'].coins[j'].1, g ∈ rows[k'].ranges :=
    fun k' lt' j' more' g mem =>
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem more', mem⟩)
  have slice : ∀ k', ∀ lt' : k' < rows.length, ∀ j' < rows[k'].coins.length,
      Part (rows[k'].data + BitVec.ofNat 64 (48 * j'), 48)
        (rows[k'].data, 48 * rows[k'].cap) := fun k' lt' j' more' => by
    have := (was.coins _ (List.getElem_mem lt')).fit
    exact part_slice (by omega)
  have undone := undo'.through was (B := coinBlock rows[k].coins[j].2 rows[k].coins[j].1) step
    spread (fun k' j' => k' = k ∧ j' = j) (taken_part mine' (by region))
    (fun q mem => (fresh q (inUndo q (inRow q mem))).mono_right (by region))
    (fun q mem => (vectorApart _ (List.getElem_mem ktx) q (inRow q mem)).symm)
    (fun q mem row inside => by
      obtain ⟨k', lt', rfl⟩ := List.getElem_of_mem inside
      by_cases same : k' = k
      · subst same
        exact (rowApart _ (List.getElem_mem lt') _ (List.getElem_mem jlt) q mem).symm
      · exact rowsApart k ktx k' lt' (Ne.symm same) q (inRow q mem) _ (.head _))
    (fun k' lt' j' more' stays g inside q mem => by
      by_cases same : k' = k
      · subst same
        exact coinsApart _ (List.getElem_mem lt') j jlt j' more'
          (fun eq => stays ⟨rfl, eq.symm⟩) q mem g inside
      · exact rowsApart k ktx k' lt' (Ne.symm same) q (inRow q mem) g
          (scriptOf k' lt' j' more' g inside))
    (fun g mem => (away' g mem).mono_right (by region))
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region,
        (((fresh _ (inUndo _ rowRange)).mono slotPart).mono_right (by region))⟩)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨((fresh _ (List.mem_cons_self ..)).mono_right (by region)).symm,
        (vectorApart _ (List.getElem_mem ktx) _ rowRange).symm.mono slotPart⟩)
    (fun k' lt' j' more' stays => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨(((fresh _ (rowOf k' lt' _ (.head _))).mono (slice k' lt' j' more')).mono_right
        (by region)).symm, ?_⟩
      by_cases same : k' = k
      · subst same
        have := (was.coins _ (List.getElem_mem lt')).fit
        rcases Nat.lt_or_gt_of_ne (fun eq : j' = j => stays ⟨rfl, eq⟩) with less | above
        · exact slice_apart (o := 48 * j') (q := 48 * j) (by omega) (by omega)
        · exact (slice_apart (o := 48 * j) (q := 48 * j') (by omega) (by omega)).symm
      · exact ((rowsApart k ktx k' lt' (Ne.symm same) _ rowRange _ (.head _)).mono
          slotPart).mono_right (slice k' lt' j' more'))
    (fun k' lt' j' more' stays g inside => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      have inG := scriptOf k' lt' j' more' g inside
      refine ⟨((fresh g (rowOf k' lt' g inG)).mono_right (by region)).symm, ?_⟩
      by_cases same : k' = k
      · subst same
        exact (rowApart _ (List.getElem_mem lt') _ (List.getElem_mem more') g inside).mono
          slotPart
      · exact (rowsApart k ktx k' lt' (Ne.symm same) _ rowRange g inG).mono slotPart)
    (fun k' lt' j' more' now => by
      obtain ⟨rfl, rfl⟩ := now
      exact gone')
  have undone' : UndoNow p H (r 4 - 392#64) ub cap rows F'
      (fun k' j' => k' < k ∨ k' = k ∧ j' < j) after :=
    undone.congr fun k' _ j' _ => by omega
  have frame : ∀ (a : Word) (n : Nat), Part (a, n) (r 4 - 456#64, 464) →
      Copy heap after a a n := by
    intro a n part
    have early : Copy heap mid a a n := copy_of_changes stores
      ((by region : Apart (r 4 - 464#64, 8) (r 4 - 456#64, 464)).mono_right part)
    have late : Copy mid after a a n := by
      refine step.copy (taken_part mine' (part.trans (by region))) fun x mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · exact (away' x mem).mono_right (part.trans (by region))
        · exact (fresh x (inUndo x (inRow x mem))).mono_right (part.trans (by region))
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact Apart.mono_right (by region : Apart (r 4 - 66072#64, 65608)
            (r 4 - 456#64, 464)) part
        · rw [List.mem_singleton.mp mem]
          exact ((fresh _ (inUndo _ rowRange)).mono slotPart).mono_right
            (part.trans (by region))
    exact fun i lt => (late i lt).trans (early i lt)
  have locals' : Locals r fs block index v m₀ after :=
    locals.copied (frame _ _ (by region)) (frame _ _ (by region))
  have sp : q 4 = r 4 - 456#64 := by rw [q4]; bv_omega
  have reg3 : q 3 = BitVec.ofNat 64 (104 * j) := by x_fact
  have reg5 : q 5 = r 4 - 8#64 := by x_fact
  have reg12 : q 12 = t := by
    have := state.u12
    x_fact
  have reg13 : q 13 = u 13 := by x_fact
  have reg14 : q 14 = 14757395258967641293#64 := by
    have := state.u14
    x_fact
  have reg15 : q 15 = ub + BitVec.ofNat 64 (24 * k) := by
    have := state.u15
    x_fact
  have slot' : readLE after (r 4 - 400#64) 8 = BitVec.ofNat 64 (48 * j) :=
    (read_copied (frame _ 8 (by region))).trans slot
  have outer' : readLE after (r 4 - 416#64) 8 = w16 :=
    (read_copied (frame _ 8 (by region))).trans state.outer
  have offset' : readLE after (r 4 - 448#64) 8 = w24 :=
    (read_copied (frame _ 8 (by region))).trans state.offset
  have head' := undone'.head.1
  have row' := (undone'.headers k ktx).1
  have vin : readLE after t 8 = readLE m₀ t 8 := by
    refine read_copied (fixed_copy (p := user p) (walk'.same.trans frozen)
      (show Fixed (user p).writable (t, 8) from ?_))
    have : Fixed (user p).writable (t, 24) := object.inputs.header.fixed
    region
  have vinShown : Shown (reads p) 8 (t, 8) := by
    have : Shown (reads p) 8 (t, 24) := object.inputs.header.shown
    region
  have rowShown : Shown (reads p) 8 (ub + BitVec.ofNat 64 (24 * k), 8) := by
    have whole' : Owned (reads p) (writes p) 8 (ub, 24 * cap) := was.own
    have := was.fit
    have wrap := was.wrap
    refine ⟨?_, whole'.read.field (24 * k) 8 (by omega)⟩
    have aligned : ub.toNat % 8 = 0 := whole'.aligned
    change (ub + BitVec.ofNat 64 (24 * k)).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 * k) (by omega),
      Nat.mod_eq_of_lt (a := ub.toNat + 24 * k) (by omega)]
    omega
  have eax : BitVec.setWidth 32 (q 0) = 0#32 := by
    rw [flag, missing]
    rfl
  have code' := (code.frozen (walk'.same.trans frozen)) .disconnectBlock
  rw [ret]
  x_run code'
  rw [eax, ite_eq_right (by decide : ¬(0#32 : BitVec 32) = 2#32)]
  x_run code'
  have changes : Changes [(r 4 - 400#64, 8)] after (Btcd.RiscV.storeLE 8 after
      (r 4 + 18446744073709551216#64) (BitVec.ofNat 64 (48 * j) + 18446744073709551568#64)) := by
    region
  have stored := walked.stored ground changes (by unfold disconnectStack; region) (by region)
    undone' was new
  obtain ⟨walk'', undo'', same''⟩ := stored
  have written : readLE (Btcd.RiscV.storeLE 8 after (r 4 + 18446744073709551216#64)
      (BitVec.ofNat 64 (48 * j) + 18446744073709551568#64)) (r 4 - 400#64) 8 =
      BitVec.ofNat 64 (48 * j) + 18446744073709551568#64 := by x_fact
  have copy : ∀ (a : Word) (n : Nat), Apart (r 4 - 400#64, 8) (a, n) →
      Copy after (Btcd.RiscV.storeLE 8 after (r 4 + 18446744073709551216#64)
        (BitVec.ofNat 64 (48 * j) + 18446744073709551568#64)) a a n :=
    fun a n apart => copy_of_changes changes apart
  have locals'' := locals'.copied (copy _ 56 (by region)) (copy _ 72 (by region))
  have result := still_clean (u 13) (q 0) u13 eax
  have state' : ∀ v : Nat → Word, v 4 = q 4 → v 5 = q 5 → v 12 = q 12 →
      v 13 = BitVec.setWidth 64 (BitVec.setWidth 32 (u 13) &&& BitVec.setWidth 32
        (blend 8 (q 0) (if BitVec.setWidth 32 (q 0) = 1#32 then 0#8 else 1#8))) →
      v 14 = q 14 → v 15 = q 15 → Forward v →
      InState r t (ub + BitVec.ofNat 64 (24 * k)) w16 w24 v (Btcd.RiscV.storeLE 8 after
        (r 4 + 18446744073709551216#64) (BitVec.ofNat 64 (48 * j) + 18446744073709551568#64)) :=
    fun v v4 v5 v12 v13 v14 v15 vdf =>
      { u4 := v4.trans sp, u5 := v5.trans reg5, u12 := v12.trans reg12,
        u13 := by rw [v13]; exact result, u14 := v14.trans reg14, u15 := v15.trans reg15,
        df := vdf
        outer := (read_copied (copy _ 8 (by region))).trans outer'
        offset := (read_copied (copy _ 8 (by region))).trans offset' }
  have small104 : 104 * j < 2 ^ 63 := by omega
  refine leads_branch (fun stop => ?_) fun go => ?_
  · have zero : j = 0 := by
      have none : BitVec.ofNat 64 (104 * j) = 0#64 := add_eq_right.mp stop
      have number := congrArg BitVec.toNat none
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at number
      exact (Nat.mul_eq_zero.mp number).resolve_left (by decide)
    refine last zero _ _ _ F' ?_ locals'' (state' _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
    · subst zero
      exact walk''
    all_goals first | rfl | exact df | skip
    exact undo''.congr fun k' _ j' _ => by omega
  · have positive : 0 < j := by
      rcases Nat.eq_zero_or_pos j with zero | positive
      · refine absurd ?_ go
        rw [zero]
        rfl
      exact positive
    have vin' : readLE (Btcd.RiscV.storeLE 8 after (r 4 + 18446744073709551216#64)
        (BitVec.ofNat 64 (48 * j) + 18446744073709551568#64)) t 8 = readLE m₀ t 8 := by
      refine read_copied (fixed_copy (p := user p) walk''.same
        (show Fixed (user p).writable (t, 8) from ?_))
      have : Fixed (user p).writable (t, 24) := object.inputs.header.fixed
      region
    have data' := (undo''.headers k ktx).1
    have code'' := (code.frozen walk''.same) .disconnectBlock
    have t12 := state.u12
    have t15 := state.u15
    x_run code'' 1030
    have back : BitVec.ofNat 64 (104 * j) + 18446744073709551512#64 =
        BitVec.ofNat 64 (104 * (j - 1)) := back_one (by decide) positive
    have down : BitVec.ofNat 64 (48 * j) + 18446744073709551568#64 =
        BitVec.ofNat 64 (48 * (j - 1)) := back_one (by decide) positive
    refine more positive _ _ _ F' walk'' locals'' (state' _ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_
      (written.trans down) undo''
    all_goals try simp only [↓readPut]
    · exact q4.symm
    · exact reg5.symm
    · exact reg12.symm
    · exact (reg14.trans state.u14.symm).symm
    · exact reg15.symm
    · exact df
    · exact data'
    · exact vin'
    · exact back

set_option maxRecDepth 65536 in
/-- The rounds of the inputs from `j` down to the first one. -/
private theorem leads_restoreRounds (host : Host p lib fs)
    (code : Linked p CoreDisconnectAMD64.image m₀)
    (coinsCode : Linked p CoreCoinsAMD64.image m₀) (fetch : FetchesCoins V lib fs m₀)
    (add : AddsCoins V lib fs m₀) (ground : Ground p H r F₀ m₀) (object : TxAt (user p) t tx m₀)
    (was : UndoData p H (r 4 - 392#64) ub cap rows m₁)
    (new : ∀ g ∈ undoDataRanges ub cap rows, Unused H m₀ g) (ktx : k < rows.length)
    (arity : rows[k].coins.length = tx.body.inputs.val.length)
    (count : tx.body.inputs.val.length < 2 ^ 31) (nodup : tx.body.spends.Nodup)
    (gone : ∀ o ∈ tx.body.spends, o ∉ prev)
    (good : ∀ c ∈ rows[k].coins, c.1.isSpendable = true ∧ c.1.provenance.height ≠ 0)
    (room : ∃ q, V.room v m₀ (q + total)) {j c : Nat} {F : List (Word × Nat)} {u : Nat → Word}
    {f : Flags} {heap : Memory} (lt : j < tx.body.inputs.val.length)
    (walk : Walk V r v F₀ m₀ c F (prev.create
      ((tx.body.spends.zip (rows[k].coins.map Prod.fst)).drop (j + 1)).reverse) heap)
    (locals : Locals r fs block index v m₀ heap)
    (state : InState r t (ub + BitVec.ofNat 64 (24 * k)) w16 w24 u heap)
    (u0 : u 0 = rows[k].data) (u2 : u 2 = readLE m₀ t 8)
    (u3 : u 3 = BitVec.ofNat 64 (104 * j))
    (slot : readLE heap (r 4 - 400#64) 8 = BitVec.ofNat 64 (48 * j))
    (undo : UndoNow p H (r 4 - 392#64) ub cap rows F
      (fun k' j' => k' < k ∨ k' = k ∧ j' < j + 1) heap)
    (fits : c + (j + 1) * (V.cost + V.cost) ≤ total)
    (next : ∀ q g mid c' F', c' ≤ c + (j + 1) * (V.cost + V.cost) →
      Walk V r v F₀ m₀ c' F'
        (prev.create (tx.body.spends.zip (rows[k].coins.map Prod.fst)).reverse) mid →
      Locals r fs block index v m₀ mid →
      InState r t (ub + BitVec.ofNat 64 (24 * k)) w16 w24 q mid →
      UndoNow p H (r 4 - 392#64) ub cap rows F' (fun k' _ => k' < k) mid →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 1384#64, q, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 1030#64, u, f, heap, fs⟩ post := by
  induction j generalizing c F u f heap with
  | zero =>
    refine leads_restoreInput host code coinsCode fetch add ground object was new ktx arity count
      nodup gone good room lt walk locals state u0 u2 u3 slot undo (by omega)
      (fun positive => absurd positive (Nat.lt_irrefl 0)) fun _ q g mid F' => ?_
    exact next q g mid _ F' (by omega)
  | succ j ih =>
    have twice : (j + 1 + 1) * (V.cost + V.cost) =
        (j + 1) * (V.cost + V.cost) + (V.cost + V.cost) := Nat.succ_mul _ _
    refine leads_restoreInput host code coinsCode fetch add ground object was new ktx arity count
      nodup gone good room lt walk locals state u0 u2 u3 slot undo (by omega)
      (fun _ q g mid F' walk' locals' state' q0 q2 q3 slot' undo' => ?_)
      fun zero => absurd zero (Nat.succ_ne_zero j)
    rw [Nat.add_sub_cancel] at q3 slot'
    exact ih (c := c + (V.cost + V.cost)) (by omega) walk' locals' state' q0 q2 q3 slot' undo'
      (by omega) fun q' g' mid' c' F'' le => next q' g' mid' c' F'' (by omega)

/-- The two counters of the loop over the transactions lie 32 bytes apart. -/
private theorem shift_counter (a : Word) : a - 448#64 + 32#64 = a - 416#64 := by bv_omega

/-- The number of the last input, as the code counts it down in 32 bits. -/
private theorem last_input {n : Nat} (positive : 0 < n) (small : n < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) - 1#32) =
      BitVec.ofNat 64 (n - 1) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The offsets of a coin and of an input, as the code multiplies the number of the input. -/
private theorem coin_offset (x : Word) : (x + x <<< 1) <<< 4 = x * 48#64 := by bv_decide

private theorem input_offset (x : Word) : (x + (x + x <<< 1) <<< 2) <<< 3 = x * 104#64 := by
  bv_decide

/-- The factor that divides a length by the size of an input. -/
private theorem vin_count {n : Nat} (small : n < 2 ^ 31) :
    (BitVec.ofNat 64 (104 * n)).sshiftRight 3 * 5675921253449092805#64 = BitVec.ofNat 64 n := by
  have shifted : (BitVec.ofNat 64 (104 * n)).sshiftRight 3 = BitVec.ofNat 64 (13 * n) := by
    have positive : (BitVec.ofNat 64 (104 * n)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [BitVec.sshiftRight_eq_of_msb_false positive]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega
  have one : BitVec.ofNat 64 13 * 5675921253449092805#64 = 1#64 := by decide
  rw [shifted, BitVec.ofNat_mul, BitVec.mul_comm (BitVec.ofNat 64 13), BitVec.mul_assoc, one,
    BitVec.mul_one]

/-- The factor that divides a length by the size of a coin. -/
private theorem coin_count {n : Nat} (small : n < 2 ^ 31) :
    (BitVec.ofNat 64 (48 * n)).sshiftRight 4 * 12297829382473034411#64 = BitVec.ofNat 64 n := by
  have shifted : (BitVec.ofNat 64 (48 * n)).sshiftRight 4 = BitVec.ofNat 64 (3 * n) := by
    have positive : (BitVec.ofNat 64 (48 * n)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [BitVec.sshiftRight_eq_of_msb_false positive]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega
  have one : BitVec.ofNat 64 3 * 12297829382473034411#64 = 1#64 := by decide
  rw [shifted, BitVec.ofNat_mul, BitVec.mul_comm (BitVec.ofNat 64 3), BitVec.mul_assoc, one,
    BitVec.mul_one]

set_option maxRecDepth 65536 in
/-- The loop over the inputs, from the check of their number on. -/
theorem leads_restoreInputs (host : Host p lib fs) (code : Linked p CoreDisconnectAMD64.image m₀)
    (coinsCode : Linked p CoreCoinsAMD64.image m₀) (fetch : FetchesCoins V lib fs m₀)
    (add : AddsCoins V lib fs m₀) (ground : Ground p H r F₀ m₀) (object : TxAt (user p) t tx m₀)
    (was : UndoData p H (r 4 - 392#64) ub cap rows m₁)
    (new : ∀ g ∈ undoDataRanges ub cap rows, Unused H m₀ g) (ktx : k < rows.length)
    (arity : rows[k].coins.length = tx.body.inputs.val.length)
    (count : tx.body.inputs.val.length < 2 ^ 31) (nodup : tx.body.spends.Nodup)
    (gone : ∀ o ∈ tx.body.spends, o ∉ prev)
    (good : ∀ c ∈ rows[k].coins, c.1.isSpendable = true ∧ c.1.provenance.height ≠ 0)
    (room : ∃ q, V.room v m₀ (q + total)) {c : Nat} {F : List (Word × Nat)} {u : Nat → Word}
    {f : Flags} {heap : Memory} (walk : Walk V r v F₀ m₀ c F prev heap)
    (locals : Locals r fs block index v m₀ heap) (u4 : u 4 = r 4 - 456#64)
    (u5 : u 5 = r 4 - 8#64) (u12 : u 12 = t) (u13 : (u 13).setWidth 8 = 1#8)
    (u14 : u 14 = 14757395258967641293#64) (df : Forward u)
    (outer : readLE heap (r 4 - 416#64) 8 = w16)
    (offset : readLE heap (r 4 - 448#64) 8 = BitVec.ofNat 64 (24 * k))
    (undo : UndoNow p H (r 4 - 392#64) ub cap rows F (fun k' _ => k' < k + 1) heap)
    (fits : c + tx.body.inputs.val.length * (V.cost + V.cost) ≤ total)
    (next : ∀ q g mid c' F', c' ≤ c + tx.body.inputs.val.length * (V.cost + V.cost) →
      Walk V r v F₀ m₀ c' F'
        (prev.create (tx.body.spends.zip (rows[k].coins.map Prod.fst)).reverse) mid →
      Locals r fs block index v m₀ mid →
      InState r t (ub + BitVec.ofNat 64 (24 * k)) w16 (BitVec.ofNat 64 (24 * k)) q mid →
      UndoNow p H (r 4 - 392#64) ub cap rows F' (fun k' _ => k' < k) mid →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 1384#64, q, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 872#64, u, f, heap, fs⟩ post := by
  have code' := (code.frozen walk.same) .disconnectBlock
  have stack := ground.stack
  unfold disconnectStack at stack
  have now := object.frozen walk.same
  obtain ⟨vb, first, last, -, -⟩ := now.inputs.rows
  have vbIs : vb = readLE m₀ t 8 := by
    refine first.symm.trans (read_copied (fixed_copy (p := user p) walk.same
      (show Fixed (user p).writable (t, 8) from ?_)))
    have : Fixed (user p).writable (t, 24) := object.inputs.header.fixed
    region
  have vinShown : Shown (reads p) 8 (t, 24) := object.inputs.header.shown
  have undoAt := undo.head.1
  obtain ⟨data, ends, -⟩ := undo.headers k ktx
  have rowShown : Shown (reads p) 8 (ub + BitVec.ofNat 64 (24 * k), 24) := by
    have whole' : Owned (reads p) (writes p) 8 (ub, 24 * cap) := was.own
    have := was.fit
    have wrap := was.wrap
    refine ⟨?_, whole'.read.field (24 * k) 24 (by omega)⟩
    have aligned : ub.toNat % 8 = 0 := whole'.aligned
    change (ub + BitVec.ofNat 64 (24 * k)).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 * k) (by omega),
      Nat.mod_eq_of_lt (a := ub.toNat + 24 * k) (by omega)]
    omega
  have length : ∀ a : Word, ∀ n : Nat, a + BitVec.ofNat 64 n - a = BitVec.ofNat 64 n :=
    fun a n => by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x_run code' 1030
  rw [length, length, arity, vin_count count, coin_count count, ite_eq_left rfl]
  x_run code' 1030
  have state : ∀ v : Nat → Word, v 4 = u 4 → v 5 = u 5 → v 12 = u 12 → v 13 = u 13 →
      v 14 = u 14 → v 15 = ub + BitVec.ofNat 64 (24 * k) → Forward v → ∀ mid : Memory,
      Copy heap mid (r 4 - 448#64) (r 4 - 448#64) 40 →
      InState r t (ub + BitVec.ofNat 64 (24 * k)) w16 (BitVec.ofNat 64 (24 * k)) v mid :=
    fun v v4 v5 v12 v13 v14 v15 vdf mid copy =>
      { u4 := v4.trans u4, u5 := v5.trans u5, u12 := v12.trans u12,
        u13 := by rw [v13]; exact u13, u14 := v14.trans u14, u15 := v15, df := vdf
        outer := (read_copied (show Copy heap mid (r 4 - 416#64) (r 4 - 416#64) 8 by
          have part := copy_slice copy (o := 32) (k := 8) (by omega)
          rwa [show r 4 - 448#64 + BitVec.ofNat 64 32 = r 4 - 416#64 from
            shift_counter _] at part)).trans outer
        offset := (read_copied (show Copy heap mid (r 4 - 448#64) (r 4 - 448#64) 8 by
          have part := copy_slice copy (o := 0) (k := 8) (by omega)
          rwa [show r 4 - 448#64 + BitVec.ofNat 64 0 = r 4 - 448#64 from
            BitVec.add_zero _] at part)).trans offset }
  by_cases empty : tx.body.inputs.val.length = 0
  · rw [ite_eq_left (by rw [empty]; rfl)]
    have nothing : tx.body.spends.zip (rows[k].coins.map Prod.fst) = [] := by
      rw [show tx.body.spends = [] from List.eq_nil_of_length_eq_zero
        (by simpa [TxBody.spends] using empty), List.zip_nil_left]
    refine next _ _ heap c F (by omega) ?_ locals (state _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ heap
      fun _ _ => rfl) ?_
    · rw [nothing]
      exact walk
    all_goals try simp only [↓readPut]
    · exact u4.symm
    · exact u5.symm
    · exact u12.symm
    · exact u14.symm
    · exact df
    · exact undo.congr fun k' _ j' lt => by
        refine ⟨fun below => ?_, fun below => by omega⟩
        refine Nat.lt_of_le_of_ne (by omega) fun same => ?_
        subst same
        omega
  have nonzero : BitVec.setWidth 32 (BitVec.ofNat 64 tx.body.inputs.val.length) ≠ 0#32 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    exact empty this
  rw [ite_eq_right nonzero]
  x_run code' 1030
  have positive : 0 < tx.body.inputs.val.length := Nat.pos_of_ne_zero empty
  have times (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (b * a) := by
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  rw [last_input positive count, coin_offset, input_offset, times, times]
  have mine := walk.taken ground
  set after := Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709551216#64)
    (BitVec.ofNat 64 (48 * (tx.body.inputs.val.length - 1))) with afterIs
  have changes : Changes [(r 4 - 400#64, 8)] heap after := by
    rw [afterIs]
    region
  have slot : readLE after (r 4 - 400#64) 8 =
      BitVec.ofNat 64 (48 * (tx.body.inputs.val.length - 1)) := by
    rw [afterIs]
    x_fact
  have stored := walk.stored ground changes (by unfold disconnectStack; region) (by region)
    undo was new
  obtain ⟨walk', undo', -⟩ := stored
  have copy : ∀ (a : Word) (n : Nat), Apart (r 4 - 400#64, 8) (a, n) → Copy heap after a a n :=
    fun a n apart => copy_of_changes changes apart
  have locals' := locals.copied (copy _ 56 (by region)) (copy _ 72 (by region))
  have whole : prev.create
      ((tx.body.spends.zip (rows[k].coins.map Prod.fst)).drop
        (tx.body.inputs.val.length - 1 + 1)).reverse = prev := by
    rw [List.drop_eq_nil_of_le (by simp [TxBody.spends, arity]; omega)]
    rfl
  have times_ : (tx.body.inputs.val.length - 1 + 1) * (V.cost + V.cost) =
      tx.body.inputs.val.length * (V.cost + V.cost) := by
    rw [Nat.sub_add_cancel positive]
  have copy40 : Copy heap after (r 4 - 448#64) (r 4 - 448#64) 40 := copy _ 40 (by region)
  refine leads_restoreRounds (j := tx.body.inputs.val.length - 1) (c := c) (F := F) host code
    coinsCode fetch add ground object was new ktx arity count nodup gone good room (by omega)
    (by rw [whole]; exact walk') locals' (state _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ after copy40) ?_ ?_ ?_
    slot (undo'.congr fun k' _ j' lt => ?_) (by omega)
    fun q g mid c' F' le => next q g mid c' F' (by omega)
  all_goals try simp only [↓readPut]
  all_goals first
    | exact u4.symm | exact u5.symm | exact u12.symm | exact u14.symm | exact df | exact vbIs
    | skip
  · refine ⟨fun below => ?_, fun below => by omega⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ below) with less | same
    · exact .inl less
    · subst same
      exact .inr ⟨rfl, by omega⟩

end BtcLean.Impl.ISA.X86.Chain
