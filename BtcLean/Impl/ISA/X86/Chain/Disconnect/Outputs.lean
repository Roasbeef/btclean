import BtcLean.Impl.ISA.X86.Chain.Disconnect.Locals
import BtcLean.Impl.ISA.X86.Chain.Disconnect.NextOutput
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Output
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Stores

/-!
# The loop over the outputs

The loop takes the coins of the outputs of one transaction out of the view.

Checked claims:

* `leads_removeOutputs`: after the loop the view has none of these coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given TxAt Unused fixed_copy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs v t b w16 w24 block index ub : Word} {r : Nat → Word} {cb : Bool} {c cap total : Nat}
  {F₀ : List (Word × Nat)} {prev : UtxoSet} {tx : Tx} {height : Nat} {rows : List UndoRow}
  {whole : Nat → Nat → Prop} {m₀ m₁ : Memory} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The rounds of the outputs from `o` on. -/
theorem leads_removeOutputs (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (code : Linked p CoreDisconnectAMD64.image m₀) (spend : SpendsCoins V lib fs m₀)
    (ground : Ground p H r F₀ m₀) (object : TxAt (user p) t tx m₀)
    (begin : readLE m₀ (t + 24#64) 8 = b)
    (indexGiven : Given (user p) 4 (index + 24#64, 4))
    (heightAt : readLE m₀ (index + 24#64) 4 = BitVec.ofNat 64 height)
    (was : UndoData p H (r 4 - 392#64) ub cap rows m₁)
    (new : ∀ g ∈ undoDataRanges ub cap rows, Unused H m₀ g)
    (small : tx.body.outputs.val.length ≤ 2 ^ 32)
    (apart : ∀ x ∈ (tx.coreOutputs height).map Prod.fst, x ∉ prev)
    (room : ∃ k, V.room v m₀ (k + total)) (cbIs : cb = decide tx.Coinbase) {left o c : Nat}
    {F : List (Word × Nat)} {u : Nat → Word} {f : Flags} {heap : Memory}
    (walk : Walk V r v F₀ m₀ c F (prev.create (tx.coreOutputsFrom height o)) heap)
    (locals : Locals r fs block index v m₀ heap)
    (state : OutState r t cb o w16 w24 tx.txid.bytes u heap) (u2 : u 2 = b)
    (undo : UndoNow p H (r 4 - 392#64) ub cap rows F whole heap)
    (count : o + left = tx.body.outputs.val.length) (some : 0 < left)
    (fits : c + left * V.cost ≤ total)
    (next : ∀ q g mid c' F', c' ≤ c + left * V.cost →
      Walk V r v F₀ m₀ c' F' prev mid → Locals r fs block index v m₀ mid →
      OutState r t cb tx.body.outputs.val.length w16 w24 tx.txid.bytes q mid →
      UndoNow p H (r 4 - 392#64) ub cap rows F' whole mid →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 664#64, q, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 448#64, u, f, heap, fs⟩ post := by
  induction left generalizing o c F u f heap with
  | zero => omega
  | succ left ih =>
    subst cbIs
    have lt : o < tx.body.outputs.val.length := by omega
    have step : (left + 1) * V.cost = left * V.cost + V.cost := Nat.succ_mul _ _
    refine leads_removeOutput (o := o) host cover code spend ground walk locals state u2 object
      begin indexGiven heightAt was new undo lt small apart room (by omega)
      fun q g mid c' F' le walk' locals' state' q2 undo' => ?_
    have now := object.frozen walk'.same
    obtain ⟨data, first, last, span, -⟩ := now.outputs.rows
    have header : Given (user p) 8 (t + 24#64, 24) := by
      have whole' := now.object
      exact ⟨by have := whole'.shown; region, by have := whole'.fixed; region⟩
    have beginNow : readLE mid (t + 24#64) 8 = b := by
      have word : Given (user p) 8 (t + 24#64, 8) := by
        have whole' := object.object
        exact ⟨by have := whole'.shown; region, by have := whole'.fixed; region⟩
      exact (read_copied (fixed_copy (p := user p) walk'.same word.fixed)).trans begin
    obtain rfl : data = b := first.symm.trans beginNow
    have at_ : t + 24#64 + 8#64 = t + 32#64 := by rw [BitVec.add_assoc]; rfl
    rw [at_] at last
    have stack := ground.stack
    have stored : ∀ {mid'}, Changes [(r 4 - 400#64, 8)] mid mid' →
        Walk V r v F₀ m₀ c' F' (prev.create (tx.coreOutputsFrom height (o + 1))) mid' ∧
          Locals r fs block index v m₀ mid' ∧
          UndoNow p H (r 4 - 392#64) ub cap rows F' whole mid' := by
      intro mid' changes
      have kept := walk'.stored ground changes (by unfold disconnectStack; region) (by region)
        undo' was new
      refine ⟨kept.1, ?_, kept.2.1⟩
      exact locals'.copied (copy_of_changes changes (by region))
        (copy_of_changes changes (by region))
    refine leads_nextOutput (o := o) (ob := data) (n := tx.body.outputs.val.length)
      (code.frozen walk'.same) stack state' q2 header.shown last
      (by omega) lt (le_of_eq (by rw [Hash256.bytes, Hash256.length_val]))
      (fun more v' g' mid' state'' v2 _ changes => ?_) fun done v' g' mid' state'' changes => ?_
    · have all := stored changes
      exact ih (o := o + 1) (c := c') all.1 all.2.1 state'' v2 all.2.2 (by omega) (by omega)
        (by omega) fun q' g'' mid'' c'' F'' le' => next q' g'' mid'' c'' F'' (by omega)
    · have all := stored changes
      have end_ : tx.coreOutputsFrom height (o + 1) = [] :=
        tx.coreOutputsFrom_of_le height (by omega)
      have walked := all.1
      rw [end_] at walked
      rw [done] at state''
      exact next v' g' mid' c' F' (by omega) walked all.2.1 state'' all.2.2

end BtcLean.Impl.ISA.X86.Chain
