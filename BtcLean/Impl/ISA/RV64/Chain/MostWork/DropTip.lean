import BtcLean.Impl.ISA.RV64.Chain.MostWork.Selecting
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
  # The removal of a failed candidate in Core on RV64

  Checked claims:
  * `leads_dropTip`: the call of `erase` for an entry that the node cannot follow continues the
    choice of the best chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell e : Word} {K : ChainPlace}
  {V V' : ChainView} {r u : Nat → Word} {m heap : Memory} {c : Nat}

/-- The state after the removal of the entry `e`. -/
def DroppedTip (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (K : ChainPlace) (V : ChainView) (r : Nat → Word) (m : Memory) (V' : ChainView) (c : Nat)
    (e : Word) (u : Nat → Word) (heap : Memory) (v : Nat → Word) (fin : Memory) : Prop :=
  ∃ T gone, Dropped V'.tips V'.key e T gone ∧
    Selecting p lib H cell K V r m { V' with tips := T } c fin ∧
      Keeps [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u ∧
        Copy heap fin (r 2 - 168#64) (r 2 - 168#64) 16

/-- The call of `erase` for the entry at `a`. The function returns to `back`. -/
theorem leads_dropTip {a back : Word} (cover : TipCover p lib H)
    (stack : Owned p.readable p.writable 16 (selectStack r))
    (state : Selecting p lib H cell K V r m V' c heap) (known : e ∈ K.known)
    (bad : ¬Usable K.tree V.active V.status e) (u1 : u 1 = back) (link : back.toNat % 2 = 0)
    (u2 : u 2 = r 2 - 208#64) (u10 : u 10 = K.state + 152#64)
    (u11 : u 11 = a) (slot : Shown p.readable 8 (a, 8))
    (above : Apart (r 2 - 4496#64, 4288) (a, 8)) (value : readLE heap a 8 = e) :
    Leads p lib ⟨coreRV64TipEraseBase, u, heap⟩
      (Reached back (DroppedTip p lib H cell K V r m V' c e u heap)) := by
  subst u1 u11
  have ⟨host, code, _⟩ := state.saved
  have low : u 2 - 4288#64 = r 2 - 4496#64 := by
    rw [u2, BitVec.sub_sub]
    rfl
  have header : u 10 + 8#64 = K.state + 160#64 := by rw [u10, BitVec.add_assoc]; rfl
  have number : u 10 + 40#64 = K.state + 192#64 := by rw [u10, BitVec.add_assoc]; rfl
  have part : Part (r 2 - 4496#64, 4288) (selectStack r) := .head (by decide)
  have run := leads_tipErase (H := H) (r := u) (m := heap) (t := V'.tips) (key := V'.key)
    (k := e) (R := K.tree.ranks) host code cover link (by rw [low]; region) (by
      rw [low, header]
      exact state.here.search part known slot value above)
    state.here.sorted (by rw [number]; exact state.here.count)
  refine (run.frozen host.keep).mono ?_
  rintro ⟨_, v, fin⟩ ⟨⟨⟨rfl, top, kept⟩, _, erased⟩, same⟩
  dsimp only at top kept same erased
  replace kept : Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u := kept
  rw [tipEraseParts, low, header] at erased
  obtain ⟨T, gone, dropped, next, frame⟩ := state.erased same erased bad
  have slots : Copy heap fin (r 2 - 168#64) (r 2 - 168#64) 16 := by
    have := copy_slice (o := 40) (k := 16) frame (by decide)
    rwa [show r 2 - 208#64 + BitVec.ofNat 64 40 = r 2 - 168#64 by bv_decide] at this
  exact ⟨rfl, T, gone, dropped, next, keeps_cons top kept, slots⟩

end BtcLean.Impl.ISA.RV64.Chain
