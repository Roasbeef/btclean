import BtcLean.Impl.ISA.X86.Chain.Disconnect.Inputs
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Outputs
import BtcLean.Impl.ISA.X86.Chain.Disconnect.TxHead

/-!
# The loop over the transactions

`DisconnectBlock` undoes the transactions of the block, the last one first. For each it takes
the outputs out of the view, and unless it is the coinbase it puts the spent coins back.

Checked claims:

* `leads_txs`: after the loop the view stands for the set before the first transaction.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given Spread TxAt Unused fixed_copy changes_copy)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The room that the disconnection of the transactions can take. -/
def disconnectWork (cost : Nat) (txs : List Tx) : Nat :=
  (txs.map fun tx =>
    tx.body.outputs.val.length * cost + tx.body.inputs.val.length * (cost + cost)).sum

/-- What the loop needs of the block, of its undo data and of the coin sets. The transaction
pointers are at `vb`, and `views i` is the set before the transaction `i`. -/
structure TxFacts (p : Permissions) (vb : Word) (txs : List Tx) (height : Nat)
    (rows : List UndoRow) (views : Nat → UtxoSet) (m : Memory) : Prop where
  /-- The pointers can be read. -/
  entry : ∀ i < txs.length, Given (user p) 8 (vb + BitVec.ofNat 64 (16 * i), 8)
  /-- They point to the transactions. -/
  object : ∀ i, ∀ lt : i < txs.length,
    TxAt (user p) (readLE m (vb + BitVec.ofNat 64 (16 * i)) 8) txs[i] m
  /-- Their number. -/
  count : rows.length + 1 = txs.length
  /-- The set after a transaction. -/
  applied : ∀ i, ∀ lt : i < txs.length, views (i + 1) =
    ((views i).spend txs[i].body.spends).create (txs[i].coreOutputs height)
  /-- The outputs of a transaction were not there before it. -/
  fresh : ∀ i, ∀ lt : i < txs.length, ∀ o ∈ (txs[i].coreOutputs height).map Prod.fst,
    o ∉ (views i).spend txs[i].body.spends
  /-- The coinbase spends nothing. -/
  first : ∀ lt : 0 < txs.length, (views 0).spend txs[0].body.spends = views 0
  /-- Each other transaction has a row with the coins that it spent. -/
  spent : ∀ k, ∀ lt : k < rows.length, ∀ more : k + 1 < txs.length,
    rows[k].coins.length = txs[k + 1].body.inputs.val.length ∧ txs[k + 1].body.spends.Nodup ∧
      views (k + 1) = ((views (k + 1)).spend txs[k + 1].body.spends).create
        (txs[k + 1].body.spends.zip (rows[k].coins.map Prod.fst)).reverse ∧
      ∀ c ∈ rows[k].coins, c.1.isSpendable = true ∧ c.1.provenance.height ≠ 0
  /-- The sizes of the transactions. -/
  small : ∀ tx ∈ txs, tx.body.inputs.val.length < 2 ^ 31 ∧ tx.body.outputs.val.length ≤ 2 ^ 32

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs v vb block index ub : Word} {r : Nat → Word} {height cap total : Nat}
  {F₀ : List (Word × Nat)} {txs : List Tx} {rows : List UndoRow} {views : Nat → UtxoSet}
  {m₀ m₁ : Memory} {post : State → Prop}

/-- The work of the transactions up to `i`. -/
private theorem work_take (cost : Nat) {i : Nat} (lt : i < txs.length) :
    disconnectWork cost (txs.take (i + 1)) = disconnectWork cost (txs.take i) +
      (txs[i].body.outputs.val.length * cost + txs[i].body.inputs.val.length * (cost + cost)) := by
  unfold disconnectWork
  rw [List.take_succ_eq_append_getElem lt, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

/-- The state in which the loop leaves the frame. -/
private abbrev Done (p : Permissions) (lib : Library) (H : Heap (UserData p)) (V : CoinView p H)
    (r : Nat → Word) (fs v block index ub : Word) (cap total : Nat) (rows : List UndoRow)
    (F₀ : List (Word × Nat)) (coins : UtxoSet) (m₀ : Memory) (post : State → Prop) : Prop :=
  ∀ q g mid c F, c ≤ total → Walk V r v F₀ m₀ c F coins mid →
    Locals r fs block index v m₀ mid → q 4 = r 4 - 456#64 → q 5 = r 4 - 8#64 →
    (q 13).setWidth 8 = 1#8 → Forward q →
    UndoNow p H (r 4 - 392#64) ub cap rows F (fun k _ => k < 0) mid →
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 682#64, q, g, mid, fs⟩ post

set_option maxRecDepth 65536 in
/-- The rest of the round of the transaction `i`, after its outputs. -/
private theorem leads_txTail (host : Host p lib fs)
    (code : Linked p CoreDisconnectAMD64.image m₀)
    (coinsCode : Linked p CoreCoinsAMD64.image m₀) (fetch : FetchesCoins V lib fs m₀)
    (add : AddsCoins V lib fs m₀) (ground : Ground p H r F₀ m₀)
    (facts : TxFacts p vb txs height rows views m₀)
    (vtx : Given (user p) 8 (block + 80#64, 8)) (vtxAt : readLE m₀ (block + 80#64) 8 = vb)
    (was : UndoData p H (r 4 - 392#64) ub cap rows m₁)
    (new : ∀ g ∈ undoDataRanges ub cap rows, Unused H m₀ g)
    (room : ∃ q, V.room v m₀ (q + total)) {i c : Nat} (lt : i < txs.length)
    {F : List (Word × Nat)} {u : Nat → Word} {f : Flags} {heap : Memory}
    (walk : Walk V r v F₀ m₀ c F ((views i).spend txs[i].body.spends) heap)
    (locals : Locals r fs block index v m₀ heap) (u4 : u 4 = r 4 - 456#64)
    (u5 : u 5 = r 4 - 8#64) (u12 : u 12 = readLE m₀ (vb + BitVec.ofNat 64 (16 * i)) 8)
    (u13 : (u 13).setWidth 8 = 1#8) (u14 : u 14 = 14757395258967641293#64) (df : Forward u)
    (outer : readLE heap (r 4 - 416#64) 8 = BitVec.ofNat 64 (16 * i))
    (offset : readLE heap (r 4 - 448#64) 8 = BitVec.ofNat 64 (24 * i) - 24#64)
    (undo : UndoNow p H (r 4 - 392#64) ub cap rows F (fun k _ => k < i) heap)
    (fits : c + txs[i].body.inputs.val.length * (V.cost + V.cost) +
      disconnectWork V.cost (txs.take i) ≤ total)
    (next : ∀ j, i = j + 1 → ∀ q g mid c' F',
      Walk V r v F₀ m₀ c' F' (views (j + 1)) mid → Locals r fs block index v m₀ mid →
      q 1 = vb → q 4 = r 4 - 456#64 → q 5 = r 4 - 8#64 → (q 13).setWidth 8 = 1#8 →
      q 14 = 14757395258967641293#64 → Forward q →
      readLE mid (r 4 - 416#64) 8 = BitVec.ofNat 64 (16 * j) →
      readLE mid (r 4 - 448#64) 8 = BitVec.ofNat 64 (24 * j) - 24#64 →
      UndoNow p H (r 4 - 392#64) ub cap rows F' (fun k _ => k < j) mid →
      c' + disconnectWork V.cost (txs.take (j + 1)) ≤ total →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 285#64, q, g, mid, fs⟩ post)
    (done : Done p lib H V r fs v block index ub cap total rows F₀ (views 0) m₀ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 664#64, u, f, heap, fs⟩ post := by
  have code' := (code.frozen walk.same) .disconnectBlock
  have stack := ground.stack
  unfold disconnectStack at stack
  have df' := df
  x_run code'
  cases i with
  | zero =>
    rw [ite_eq_left (show (0#64 : Word) = BitVec.ofNat 64 (16 * 0) from rfl)]
    have small := (facts.small _ (List.getElem_mem lt)).1
    rw [facts.first lt] at walk
    exact done _ _ heap c F (by omega) walk locals u4 u5 u13 df' undo
  | succ j =>
    have count := facts.count
    have ktx : j < rows.length := by omega
    have few := (facts.small _ (List.getElem_mem lt)).1
    have nonzero : (0#64 : Word) ≠ BitVec.ofNat 64 (16 * (j + 1)) := fun eq => by
      have number := congrArg BitVec.toNat eq
      have zero : (0#64 : Word).toNat = 0 := rfl
      have := was.fit
      have := was.wrap
      simp only [BitVec.toNat_ofNat] at number
      rw [Nat.mod_eq_of_lt (a := 16 * (j + 1)) (by omega)] at number
      omega
    rw [ite_eq_right nonzero]
    obtain ⟨arity, nodup, restored, good⟩ := facts.spent j ktx lt
    have back : BitVec.ofNat 64 (24 * (j + 1)) - 24#64 = BitVec.ofNat 64 (24 * j) := by
      rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_sub_cancel]
    rw [back] at offset
    refine leads_restoreInputs (k := j) (tx := txs[j + 1]) (rows := rows)
      (t := readLE m₀ (vb + BitVec.ofNat 64 (16 * (j + 1))) 8)
      (prev := (views (j + 1)).spend txs[j + 1].body.spends) (c := c) (F := F)
      (total := total) host code coinsCode fetch add ground (facts.object _ lt) was new ktx arity
      few nodup (fun o mem => Finmap.lookup_eq_none.mp (UtxoSet.lookup_spend_of_mem mem)) good room
      walk locals u4 u5 u12 u13 u14 df' outer offset undo (by omega)
      fun q g mid c' F' le walk' locals' state' undo' => ?_
    rw [← restored] at walk'
    have q4 := state'.u4
    have q5 := state'.u5
    have q13 := state'.u13
    have q14 := state'.u14
    have qdf := state'.df
    have outer' := state'.outer
    have offset' := state'.offset
    have pointer := locals'.block
    have vtxNow : readLE mid (block + 80#64) 8 = vb :=
      (read_copied (fixed_copy (p := user p) walk'.same vtx.fixed)).trans vtxAt
    have vtxShown : Shown (reads p) 8 (block + 80#64, 8) := vtx.shown
    have code'' := (code.frozen walk'.same) .disconnectBlock
    x_run code'' 285
    have outerNext : BitVec.ofNat 64 (16 * (j + 1)) + 18446744073709551600#64 =
        BitVec.ofNat 64 (16 * j) := by
      rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc,
        show BitVec.ofNat 64 16 + 18446744073709551600#64 = 0#64 from rfl, BitVec.add_zero]
    have offsetNext : BitVec.ofNat 64 (24 * j) + 18446744073709551592#64 =
        BitVec.ofNat 64 (24 * j) - 24#64 := by
      rw [BitVec.sub_eq_add_neg]
      rfl
    rw [outerNext, offsetNext]
    have changes : Changes [(r 4 - 416#64, 8), (r 4 - 448#64, 8)] mid
        (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 mid (r 4 + 18446744073709551200#64)
          (BitVec.ofNat 64 (16 * j))) (r 4 + 18446744073709551168#64)
          (BitVec.ofNat 64 (24 * j) - 24#64)) := by
      region
    have stored := walk'.writes ground changes
      (by
        unfold disconnectStack
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨by region, by region⟩)
      (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨by region, by region⟩) undo' was new
    obtain ⟨walk'', undo'', -⟩ := stored
    have kept : ∀ (a : Word) (n : Nat), Apart (r 4 - 416#64, 8) (a, n) →
        Apart (r 4 - 448#64, 8) (a, n) → Copy mid (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 mid
          (r 4 + 18446744073709551200#64) (BitVec.ofNat 64 (16 * j)))
          (r 4 + 18446744073709551168#64) (BitVec.ofNat 64 (24 * j) - 24#64)) a a n :=
      fun a n one two => changes_copy changes
        (List.forall_mem_cons.mpr ⟨one, List.forall_mem_singleton.mpr two⟩)
    have locals'' := locals'.kept (kept _ _ (by region) (by region))
      (kept _ _ (by region) (by region)) (kept _ _ (by region) (by region))
      (kept _ _ (by region) (by region))
    have vtxAfter := (read_copied (fixed_copy (p := user p) walk''.same vtx.fixed)).trans vtxAt
    rw [vtxAfter]
    refine next j rfl _ _ _ c' F' walk'' locals'' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ undo'' (by omega)
    · rfl
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
      exact q13
    · simp only [↓readPut]
    · exact qdf
    · x_fact
    · x_fact

/-- The loop of `DisconnectBlock` over the transactions, from the transaction `i` down to the
coinbase: the view then stands for the set before the first transaction. -/
theorem leads_txs (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (code : Linked p CoreDisconnectAMD64.image m₀)
    (coinsCode : Linked p CoreCoinsAMD64.image m₀) (fetch : FetchesCoins V lib fs m₀)
    (add : AddsCoins V lib fs m₀) (spend : SpendsCoins V lib fs m₀)
    (ground : Ground p H r F₀ m₀) (facts : TxFacts p vb txs height rows views m₀)
    (vtx : Given (user p) 8 (block + 80#64, 8)) (vtxAt : readLE m₀ (block + 80#64) 8 = vb)
    (indexGiven : Given (user p) 4 (index + 24#64, 4))
    (heightAt : readLE m₀ (index + 24#64) 4 = BitVec.ofNat 64 height)
    (was : UndoData p H (r 4 - 392#64) ub cap rows m₁)
    (new : ∀ g ∈ undoDataRanges ub cap rows, Unused H m₀ g)
    (room : ∃ q, V.room v m₀ (q + total))
    (done : Done p lib H V r fs v block index ub cap total rows F₀ (views 0) m₀ post) :
    ∀ i < txs.length, ∀ {c : Nat} {F : List (Word × Nat)} {u : Nat → Word} {f : Flags}
      {heap : Memory}, Walk V r v F₀ m₀ c F (views (i + 1)) heap →
    Locals r fs block index v m₀ heap → u 1 = vb → u 4 = r 4 - 456#64 → u 5 = r 4 - 8#64 →
    (u 13).setWidth 8 = 1#8 → u 14 = 14757395258967641293#64 → Forward u →
    readLE heap (r 4 - 416#64) 8 = BitVec.ofNat 64 (16 * i) →
    readLE heap (r 4 - 448#64) 8 = BitVec.ofNat 64 (24 * i) - 24#64 →
    UndoNow p H (r 4 - 392#64) ub cap rows F (fun k _ => k < i) heap →
    c + disconnectWork V.cost (txs.take (i + 1)) ≤ total →
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 285#64, u, f, heap, fs⟩ post := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i step =>
  intro lt c F u f heap walk locals u1 u4 u5 u13 u14 df outer offset undo fits
  rw [work_take V.cost lt] at fits
  have object := facts.object i lt
  have now := object.frozen walk.same
  have entry := facts.entry i lt
  have entryAt : readLE heap (vb + BitVec.ofNat 64 (16 * i)) 8 =
      readLE m₀ (vb + BitVec.ofNat 64 (16 * i)) 8 :=
    read_copied (fixed_copy (p := user p) walk.same entry.fixed)
  have countAt : readLE heap (readLE m₀ (vb + BitVec.ofNat 64 (16 * i)) 8 + 24#64) 8 =
      readLE m₀ (readLE m₀ (vb + BitVec.ofNat 64 (16 * i)) 8 + 24#64) 8 :=
    object.outputs.header.first walk.same 8 (by decide)
  have applied := facts.applied i lt
  have small := (facts.small _ (List.getElem_mem lt)).2
  refine leads_txHead (code.frozen walk.same) ground.stack now entry.shown entryAt u1 u4 u5 u13
    u14 df outer offset (fun more v2 g mid changes state second => ?_)
    fun empty v2 g mid changes q4 q5 q12 q13 q14 qdf => ?_
  · have stored := walk.writes ground changes
      (by
        unfold disconnectStack
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨by region, by region⟩)
      (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        exact ⟨by region, by region⟩) undo was new
    obtain ⟨walk', undo', -⟩ := stored
    have kept : ∀ (a : Word) (n : Nat), Apart (r 4 - 232#64, 32) (a, n) →
        Apart (r 4 - 400#64, 8) (a, n) → Copy heap mid a a n := fun a n one two =>
      changes_copy changes (List.forall_mem_cons.mpr ⟨one, List.forall_mem_singleton.mpr two⟩)
    have locals' := locals.kept (kept _ _ (by region) (by region))
      (kept _ _ (by region) (by region)) (kept _ _ (by region) (by region))
      (kept _ _ (by region) (by region))
    rw [applied] at walk'
    refine leads_removeOutputs (o := 0) (left := txs[i].body.outputs.val.length)
      (prev := (views i).spend txs[i].body.spends) (tx := txs[i]) (c := c) (total := total)
      host cover code spend ground object rfl indexGiven heightAt was new small (facts.fresh i lt)
      room rfl walk' locals' state (second.trans countAt) undo' (by omega) more (by omega)
      fun q g' mid' c' F' le walk'' locals'' state' undo'' => ?_
    exact leads_txTail host code coinsCode fetch add ground facts vtx vtxAt was new room lt
      walk'' locals'' state'.u4 state'.u5 state'.u12 state'.u13 state'.u14 state'.df
      state'.outer state'.row undo'' (by omega)
      (fun j eq q g mid c' F' w l q1 q4 q5 q13 q14 qdf out off un work => by
        exact step j (by omega) (by omega) w l q1 q4 q5 q13 q14 qdf out off un work) done
  · have stored := walk.writes ground changes
      (by
        unfold disconnectStack
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        region)
      (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]
        region) undo was new
    obtain ⟨walk', undo', -⟩ := stored
    have kept : ∀ (a : Word) (n : Nat), Apart (r 4 - 232#64, 32) (a, n) →
        Copy heap mid a a n := fun a n one =>
      changes_copy changes (List.forall_mem_singleton.mpr one)
    have locals' := locals.kept (kept _ _ (by region)) (kept _ _ (by region))
      (kept _ _ (by region)) (kept _ _ (by region))
    rw [applied, ← Tx.coreOutputsFrom_zero, Tx.coreOutputsFrom_of_le _ _ (by omega)] at walk'
    exact leads_txTail host code coinsCode fetch add ground facts vtx vtxAt was new room lt
      walk' locals' q4 q5 q12 q13 q14 qdf
      ((read_copied (kept _ 8 (by region))).trans outer)
      ((read_copied (kept _ 8 (by region))).trans offset) undo' (by omega)
      (fun j eq q g mid c' F' w l q1 q4 q5 q13 q14 qdf out off un work => by
        exact step j (by omega) (by omega) w l q1 q4 q5 q13 q14 qdf out off un work) done

end BtcLean.Impl.ISA.X86.Chain
