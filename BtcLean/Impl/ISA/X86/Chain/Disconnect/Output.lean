import BtcLean.Consensus.DisconnectBlock
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.X86.Chain.Disconnect.CoinChecked
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Locals
import BtcLean.Impl.ISA.X86.Chain.Disconnect.ScriptBytes
import BtcLean.Impl.ISA.X86.Chain.Disconnect.ScriptStart
import BtcLean.Impl.ISA.X86.Chain.Disconnect.SpendOutput
import BtcLean.Impl.ISA.X86.Chain.Disconnect.SpendableTest
import BtcLean.Impl.ISA.X86.Chain.Disconnect.UndoNow

/-!
# One output

One round of the loop over the outputs takes the coin of the output out of the view, if the
output has one.

Checked claims:

* `leads_removeOutput`: after the round the view does not have the output.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given OutputAt Since Spread Spells TempCoin Through TxAt Unused
  changes_frozen coinBlock copy_slice fixed_copy mem_block shown_slice taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs v t b w16 w24 block index ub : Word} {r u : Nat → Word} {f : Flags} {o c cap total : Nat}
  {F₀ F : List (Word × Nat)} {prev : UtxoSet} {tx : Tx} {height : Nat} {rows : List UndoRow}
  {whole : Nat → Nat → Prop} {m₀ m₁ heap : Memory} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The round of the output `o`. -/
theorem leads_removeOutput (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (code : Linked p CoreDisconnectAMD64.image m₀) (spend : SpendsCoins V lib fs m₀)
    (ground : Ground p H r F₀ m₀)
    (walk : Walk V r v F₀ m₀ c F (prev.create (tx.coreOutputsFrom height o)) heap)
    (locals : Locals r fs block index v m₀ heap)
    (state : OutState r t (decide tx.Coinbase) o w16 w24 tx.txid.bytes u heap) (u2 : u 2 = b)
    (object : TxAt (user p) t tx m₀) (begin : readLE m₀ (t + 24#64) 8 = b)
    (indexGiven : Given (user p) 4 (index + 24#64, 4))
    (heightAt : readLE m₀ (index + 24#64) 4 = BitVec.ofNat 64 height)
    (was : UndoData p H (r 4 - 392#64) ub cap rows m₁)
    (new : ∀ g ∈ undoDataRanges ub cap rows, Unused H m₀ g)
    (undo : UndoNow p H (r 4 - 392#64) ub cap rows F whole heap)
    (lt : o < tx.body.outputs.val.length) (small : tx.body.outputs.val.length ≤ 2 ^ 32)
    (apart : ∀ x ∈ (tx.coreOutputs height).map Prod.fst, x ∉ prev)
    (room : ∃ k, V.room v m₀ (k + total)) (fits : c + V.cost ≤ total)
    (next : ∀ q g mid c' F', c' ≤ c + V.cost →
      Walk V r v F₀ m₀ c' F' (prev.create (tx.coreOutputsFrom height (o + 1))) mid →
      Locals r fs block index v m₀ mid →
      OutState r t (decide tx.Coinbase) o w16 w24 tx.txid.bytes q mid → q 2 = b →
      UndoNow p H (r 4 - 392#64) ub cap rows F' whole mid →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 408#64, q, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 448#64, u, f, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have now := object.frozen walk.same
  obtain ⟨data, first, last, span, records⟩ := now.outputs.rows
  have at_ : t + 24#64 + 8#64 = t + 32#64 := by rw [BitVec.add_assoc]; rfl
  have beginNow : readLE heap (t + 24#64) 8 = b := by
    have header : Given (user p) 8 (t + 24#64, 8) := by
      have whole' := object.object
      exact ⟨by have := whole'.shown; region, by have := whole'.fixed; region⟩
    exact (read_copied (fixed_copy (p := user p) walk.same header.fixed)).trans begin
  obtain rfl : data = b := first.symm.trans beginNow
  have output : OutputAt (user p) (data + BitVec.ofNat 64 (40 * o)) tx.body.outputs.val[o]
      heap := records.at lt
  have stack := ground.stack
  have mine := walk.taken ground
  have away := walk.off ground
  have code' := code.frozen walk.same
  refine leads_spendable (o := o) (b := data) code' stack u2 state.u5 state.df state.slot output
    (fun spendable q g kept q3 df => ?_) fun unspendable q g kept df => ?_
  swap
  · have step : tx.coreOutputsFrom height o = tx.coreOutputsFrom height (o + 1) := by
      rw [tx.coreOutputsFrom_cons height lt, ite_eq_right]
      simp [Coin.isSpendable, unspendable]
    rw [step] at walk
    have nothing : Copy heap heap (r 4 - 456#64) (r 4 - 456#64) 64 := fun _ _ => rfl
    have state' := state.copied (v := q) (heap := heap)
      (fun j mem => kept j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
      ((kept 4 (by decide)).trans state.u4) df (fun _ _ => rfl) (fun _ _ => rfl)
      (le_of_eq (by rw [Hash256.bytes, Hash256.length_val]))
    exact next q g heap c F (by omega) walk locals state' ((kept 2 (by decide)).trans u2) undo
  · have length : tx.txid.bytes.length ≤ 32 :=
      le_of_eq (by rw [Hash256.bytes, Hash256.length_val])
    set coin : Coin := ⟨tx.body.outputs.val[o], tx.blockProvenance height⟩ with coinIs
    have split : tx.coreOutputsFrom height o =
        (⟨tx.txid, UInt32.ofNat o⟩, coin) :: tx.coreOutputsFrom height (o + 1) := by
      rw [tx.coreOutputsFrom_cons height lt, ite_eq_left]
      · rfl
      simp [Coin.isSpendable, spendable]
    have distinct := tx.coreOutputsFrom_nodup height o small
    rw [split] at distinct
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    have outside : (⟨tx.txid, UInt32.ofNat o⟩ : OutPoint) ∉ prev := by
      refine apart _ (tx.coreOutputsFrom_keys height o ?_)
      rw [split]
      exact .head _
    have found : (prev.create (tx.coreOutputsFrom height o)).lookup
        ⟨tx.txid, UInt32.ofNat o⟩ = some coin := by
      rw [split]
      refine UtxoSet.lookup_create_of_mem ?_ (.head _)
      rw [← split]
      exact tx.coreOutputsFrom_nodup height o small
    have erased : (prev.create (tx.coreOutputsFrom height o)).erase ⟨tx.txid, UInt32.ofNat o⟩ =
        prev.create (tx.coreOutputsFrom height (o + 1)) := by
      rw [split]
      exact UtxoSet.erase_create_cons prev rest fresh outside
    have nothing : Copy heap heap (r 4 - 456#64) (r 4 - 456#64) 64 := fun _ _ => rfl
    have state' := state.copied (v := q) (heap := heap)
      (fun j mem => kept j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
      ((kept 4 (by decide)).trans state.u4) df (fun _ _ => rfl) (fun _ _ => rfl) length
    have more : ∃ k, V.room v heap (k + V.cost) := by
      obtain ⟨k, here⟩ := room
      refine ⟨k + total - c - V.cost, walk.through.room _ ?_⟩
      rwa [show k + total - c - V.cost + V.cost + c = k + total by omega]
    refine leads_spendOutput (coin := coin) (hash := tx.txid) host code' spend ground walk locals
      state' found more fun q' g' mid F' d q4 kept' df' walked step spread one popped blocks
        low high => ?_
    rw [erased] at walked
    have q3' : q' 3 = data + BitVec.ofNat 64 (40 * o) - data := by
      rw [kept' 3 (by decide), q3, BitVec.add_comm, BitVec.add_sub_cancel]
    have al : (q' 0).setWidth 8 = 1#8 := by
      rw [one]
      rfl
    have nowMid := object.frozen walked.same
    have headerMid : Given (user p) 8 (t + 24#64, 8) := by
      have whole' := nowMid.object
      exact ⟨by have := whole'.shown; region, by have := whole'.fixed; region⟩
    have beginMid : readLE mid (t + 24#64) 8 = data :=
      (read_copied (fixed_copy (p := user p) walked.same headerMid.fixed)).trans begin
    have outputMid : OutputAt (user p) (data + BitVec.ofNat 64 (40 * o)) tx.body.outputs.val[o]
        mid := by
      obtain ⟨data', first', -, -, records'⟩ := nowMid.outputs.rows
      obtain rfl : data' = data := first'.symm.trans beginMid
      exact records'.at lt
    have bounded := outputMid.script.small
    refine leads_scripts (coin := coin) (d := d) (a := data + BitVec.ofNat 64 (40 * o))
      (b := data) (out := tx.body.outputs.val[o]) (code.frozen walked.same) stack q3' q4
      ((kept' 5 (by decide)).trans state'.u5) ((kept' 12 (by decide)).trans state'.u12) df' al
      headerMid.shown beginMid outputMid popped rfl
      fun contents v2 g2 spelled v0 v3 v2' v1 kept2 df2 => ?_
    have midTaken := walked.taken ground
    have midAway := walked.off ground
    have coinShown : Shown (reads p) 1
        (d, tx.body.outputs.val[o].scriptPubKey.code.val.length) := by
      rcases popped.script.place with ⟨short, place⟩ | ⟨-, -, own, -⟩
      · have short' : tx.body.outputs.val[o].scriptPubKey.code.val.length ≤ 28 := short
        have : d = r 4 - 112#64 := by
          rw [place]
          bv_omega
        rw [this]
        unfold disconnectStack at stack
        generalize tx.body.outputs.val[o].scriptPubKey.code.val.length = n at short' ⊢
        have wide : Shown (reads p) 1 (r 4 - 112#64, 28) := by region
        have shown := shown_slice (al := 1) wide (o := 0) (k := n) (by omega)
        rwa [show r 4 - 112#64 + BitVec.ofNat 64 0 = r 4 - 112#64 from BitVec.add_zero _] at shown
      · have own' : Owned (reads p) (writes p) 1
            (d, tx.body.outputs.val[o].scriptPubKey.code.val.length) := own
        exact own'.toShown
    refine leads_bytes (a := d) (b := contents)
      (bytes := tx.body.outputs.val[o].scriptPubKey.code.val) (code.frozen walked.same) stack
      coinShown spelled.given.shown popped.script.same spelled.same bounded v0 v3 v2'
      ((kept2 5 (by decide)).trans ((kept' 5 (by decide)).trans state'.u5)) df2
      fun v3' g3 mid' kept3 df3 changes back => ?_
    obtain rfl : mid' = mid := eq_of_rewrite changes back
    have origin : coin.provenance = ⟨height, decide tx.Coinbase⟩ := rfl
    refine leads_checked (coin := coin) (d := d) (t := t) (b := data) (index := index)
      (height := height) (cb := decide tx.Coinbase) host cover (code.frozen walked.same) stack
      midTaken ?u1 ?u4 ?u5 ?u12 ?u15 df3 headerMid beginMid ?indexAt indexGiven.shown ?heightMid
      popped origin bounded fun v4 g4 after kept4 v42 df4 since frozen => ?_
    case u1 => rw [kept3 1 (by decide), v1]
    case u4 => rw [kept3 4 (by decide), kept2 4 (by decide), q4]
    case u5 => rw [kept3 5 (by decide), kept2 5 (by decide), kept' 5 (by decide), state'.u5]
    case u12 => rw [kept3 12 (by decide), kept2 12 (by decide), kept' 12 (by decide), state'.u12]
    case u15 => rw [kept3 15 (by decide), kept2 15 (by decide), kept' 15 (by decide), state'.u15]
    case indexAt => exact (locals.copied
      (fun i lt => low i (by omega)) high).index
    case heightMid =>
      exact (read_copied (fixed_copy (p := user p) walked.same indexGiven.fixed)).trans heightAt
    have positive : ∀ g ∈ coinBlock d coin, 0 < g.2 := fun g mem => by
      obtain ⟨more, rfl⟩ := mem_block.mp mem
      exact lt_trans (by decide : 0 < 28) more
    have below : Part (calleeStack r) (r 4 - 66072#64, 66080) := by unfold calleeStack; region
    have off : ∀ q ∈ coinBlock d coin ++ [calleeStack r], ∀ g ∈ F', Apart q g := by
      intro q mem g here
      rcases List.mem_append.mp mem with mem | mem
      · exact (blocks q mem g here).symm
      · rw [List.mem_singleton.mp mem]
        exact ((midAway g here).mono_right below).symm
    have returned : Through H (V.room v) (F' ++ coinBlock d coin) [calleeStack r] 0 mid' after :=
      since.through (fun g mem => ⟨g, List.mem_append_right _ mem, .refl⟩) positive fun k here =>
        V.room_after walked.view since frozen positive off k here
    have both : Through H (V.room v) F [calleeStack r, coinArea r] (V.cost + 0) heap after :=
      step.join returned spread (List.forall_mem_singleton.mpr
        (.inl ⟨_, List.mem_append_right _ (.head _), .refl⟩))
    rw [Nat.add_zero] at both
    have narrowed : Spread H heap F F' := fun x own gap => by
      have all := spread x own gap
      rw [outside_iff] at all ⊢
      exact fun g here => all g (List.mem_append_left _ here)
    have inside : ∀ q ∈ [calleeStack r, coinArea r], Part q (disconnectStack r) := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by unfold calleeStack disconnectStack; region,
        by unfold coinArea disconnectStack; region⟩
    have view' : V.holds v (prev.create (tx.coreOutputsFrom height (o + 1))) F' after :=
      V.after walked.view since frozen positive off
    have walk' : Walk V r v F₀ m₀ (c + V.cost) F'
        (prev.create (tx.coreOutputsFrom height (o + 1))) after :=
      { through := walk.through.join both walk.spread fun q mem =>
          .inl ⟨_, List.mem_append_right _ (.head _), inside q mem⟩
        spread := walk.spread.trans walk.through narrowed
        view := view'
        same := walked.same.trans frozen }
    have stackOff : ∀ g ∈ F' ++ coinBlock d coin, Apart g (r 4 - 66072#64, 66080) :=
      spread.apart mine away
    have frame : ∀ (a : Word) (n : Nat), Part (a, n) (r 4 - 66072#64, 66080) →
        Apart (calleeStack r) (a, n) → Copy mid' after a a n := by
      intro a n part gap i lt
      have gaps : ∀ q ∈ coinBlock d coin ++ [calleeStack r], Apart q (a, n) := by
        intro q mem
        rcases List.mem_append.mp mem with mem | mem
        · exact (stackOff q (List.mem_append_right _ mem)).mono_right part
        · rw [List.mem_singleton.mp mem]
          exact gap
      exact since.keeps.byte (taken_part midTaken part) (fun q mem => (gaps q mem).reads) lt
    have low' : Copy heap after (r 4 - 456#64) (r 4 - 456#64) 288 := fun i lt => by
      have later := frame (r 4 - 456#64) 288 (by region) (by unfold calleeStack; region)
      exact (later i lt).trans (low i lt)
    have high' : Copy heap after (r 4 - 64#64) (r 4 - 64#64) 72 := fun i lt => by
      have later := frame (r 4 - 64#64) 72 (by region) (by unfold calleeStack; region)
      exact (later i lt).trans (high i lt)
    have locals' : Locals r fs block index v m₀ after :=
      locals.copied (fun i lt => low' i (by omega)) high'
    have regs : Keeps [5, 12, 13, 14, 15] v4 u := fun j mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;>
        rw [kept4 _ (by decide), kept3 _ (by decide), kept2 _ (by decide), kept' _ (by decide),
          kept _ (by decide)]
    have sp : v4 4 = r 4 - 456#64 := by
      rw [kept4 4 (by decide), kept3 4 (by decide), kept2 4 (by decide), q4]
    have txid : Copy heap after (r 4 - 232#64) (r 4 - 232#64) 32 := by
      have part := copy_slice low' (o := 224) (k := 32) (by omega)
      have at_ : r 4 - 456#64 + BitVec.ofNat 64 224 = r 4 - 232#64 := by bv_omega
      rwa [at_] at part
    have state'' := state.copied (v := v4) (heap := after) regs sp df4
      (fun i lt => low' i (by omega)) txid length
    have statics : ∀ g ∈ undoDataRanges ub cap rows, Apart (disconnectStack r) g := fun g mem =>
      (Unused.apart (new g mem) (taken_part ground.taken
        (by unfold disconnectStack; region : Part (disconnectStack r)
          (r 4 - 66072#64, 66080)))).symm
    have undo' : UndoNow p H (r 4 - 392#64) ub cap rows F' whole after := by
      refine undo.stack_step was statics both narrowed
        (taken_part mine (by region)) (fun g here => (away g here).mono_right (by region))
        inside ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by unfold calleeStack; region, by unfold coinArea; region⟩
    exact next v4 g4 after (c + V.cost) F' le_rfl walk' locals' state'' v42 undo'

end BtcLean.Impl.ISA.X86.Chain
