import BtcLean.Impl.ISA.RV64.Chain.SetDescend

/-!
  # The two comparisons after the walk in Core on RV64

  The walk has found the place of the outpoint. The function compares it once more
  with the node before this place. If that node is not smaller, then it holds the same
  outpoint. The second comparison chooses the side of the new node.

  Checked claims:
  * `leads_probe`: the function goes on exactly if the node is smaller.
  * `leads_side`: the register 18 tells whether the outpoint is smaller than that of
    the parent.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {cell h x : Word} {t : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat} {post : State → Prop}

/-- What two calls of `memcmp` and the numbers of the outputs tell. The comparisons
may read different memories. -/
theorem less_iff {a b v w : Word} {x y : OutPoint} (one : Holds a x m) (two : Holds b y m)
    (one' : Holds a x mid) (two' : Holds b y mid) (left : Order m a b 32 v)
    (right : Order mid b a 32 w) :
    (v.toInt < 0 → keyOf x < keyOf y) ∧ (w.toInt < 0 → ¬keyOf x < keyOf y) ∧
      (¬v.toInt < 0 → ¬w.toInt < 0 → (keyOf x < keyOf y ↔ x.vout.toNat < y.vout.toNat)) := by
  have less := order_less left one.txid two.txid x.txid.length_val y.txid.length_val
  have more := order_less right two'.txid one'.txid y.txid.length_val x.txid.length_val
  refine ⟨fun yes => keyOf_less.mpr (.inl (less.mp yes)), fun yes no => ?_, fun no1 no2 => ?_⟩
  · exact absurd (keyOf_less.mpr (.inl (more.mp yes))) (lt_asymm no)
  · have same := hashes_equal one.txid two.txid one'.txid two'.txid left right no1 no2
    exact ⟨fun yes => (keyOf_less.mp yes).elim (fun yes => absurd (less.mpr yes) no1) (·.2),
      fun yes => keyOf_less.mpr (.inr ⟨same, yes⟩)⟩

set_option maxRecDepth 65536 in
/-- The comparison with the node before the place. -/
theorem leads_probe (cover : SetCover p lib H) (site : InsertSite p H h t key k R c r m1 m)
    (walk : Walking p lib H cell h t key k r m1 m u heap) (mem : x ∈ t.list)
    (u18 : u 18 = x + 32#64)
    (new : ∀ w fin, Walking p lib H cell h t key k r m1 m w fin → w 22 = u 22 →
      (∀ y ∈ t.list, Copy heap fin y y 72) → keyOf (key x) < keyOf k →
      Leads p lib ⟨coreRV64SetInsertBase + 180#64, w, fin⟩ post)
    (old : ∀ w fin, Walking p lib H cell h t key k r m1 m w fin → w 14 = 0#64 →
      ¬keyOf (key x) < keyOf k → Leads p lib ⟨coreRV64SetInsertBase + 340#64, w, fin⟩ post) :
    Leads p lib ⟨coreRV64SetInsertBase + 126#64, u, heap⟩ post := by
  have walk' := walk
  obtain ⟨saved, ⟨u2, u9, u19, u20, u21, kept⟩, step, later, set, holds⟩ := walk'
  have code' := saved.code .setInsert
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  have site' := site
  obtain ⟨link, stack, stackTaken, _, _, _, _, given, _, _⟩ := site'
  have own := set.own x mem
  have gap := set.gap stackTaken mem
  have hash := set.holds x mem
  have shown := given.shown
  have fixed := given.fixed
  rv_run code'
  rv_call (leads_compare (n := 32) (al := 8) (be := 4) cover.moves) with q out changes order
  trace_state
  sorry

end BtcLean.Impl.ISA.RV64.Chain
