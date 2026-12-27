import BtcLean.Impl.ISA.X86.Chain.MostWork.Selecting
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.Tips.TipErase

/-!
  # The removal of a failed candidate in Core on x86-64

  Checked claims:
  * `leads_dropTip`: the call of `erase` for an entry that the node cannot follow continues the
    choice of the best chain.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ChainPlace ChainView Dropped Usable)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs e : Word} {K : ChainPlace}
  {V V' : ChainView} {r u : Nat → Word} {m heap : Memory} {g : Flags} {c : Nat}

/-- The state after the removal of the entry `e`. -/
def DroppedTip (p : Permissions) (H : Heap (UserData p)) (fs : Word) (K : ChainPlace)
    (V : ChainView) (r : Nat → Word) (m : Memory) (V' : ChainView) (c : Nat) (e : Word)
    (u : Nat → Word) (heap : Memory) (v : Nat → Word) (fin : Memory) : Prop :=
  ∃ T gone, Dropped V'.tips V'.key e T gone ∧
    Selecting p H fs K V r m { V' with tips := T } c fin ∧ v 4 = r 4 - 168#64 ∧
      Keeps saved v u ∧ Forward v ∧ Copy heap fin (r 4 - 104#64) (r 4 - 104#64) 16

/-- The call of `erase` for the entry at `a`. The function returns to `back`. -/
theorem leads_dropTip {a back : Word} (host : Host p lib fs) (cover : TipCover p lib H)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4456#64, 4456))
    (state : Selecting p H fs K V r m V' c heap) (known : e ∈ K.known)
    (bad : ¬Usable K.tree V.active V.status e) (link : readLE heap (r 4 - 176#64) 8 = back)
    (canonical : Canonical back) (df : Forward u) (u4 : u 4 = r 4 - 176#64)
    (u7 : u 7 = K.state + 152#64) (u6 : u 6 = a) (slot : Shown (reads p) 8 (a, 8))
    (above : Apart (r 4 - 4456#64, 4288) (a, 8)) (value : readLE heap a 8 = e) :
    Leads p lib ⟨coreAMD64TipEraseBase, u, g, heap, fs⟩
      (Reached back fs (DroppedTip p H fs K V r m V' c e u heap)) := by
  subst u6 link
  have ⟨code, _⟩ := state.saved
  have low : u 4 - 4280#64 = r 4 - 4456#64 := by
    rw [u4, BitVec.sub_sub]
    rfl
  have header : u 7 + 8#64 = K.state + 160#64 := by rw [u7, BitVec.add_assoc]; rfl
  have number : u 7 + 40#64 = K.state + 192#64 := by rw [u7, BitVec.add_assoc]; rfl
  have part : Part (r 4 - 4456#64, 4288) (selectStack r) := .head (by decide)
  have run := leads_tipErase (H := H) (r := u) (f := g) (m := heap) (t := V'.tips) (key := V'.key)
    (k := e) (R := K.tree.ranks) host code cover (by rwa [u4]) df (by rw [low]; region)
    (by rw [u4]; region) (by
      rw [low, header]
      exact state.here.search part known slot value above)
    state.here.sorted (by rw [number]; exact state.here.count)
  refine (run.frozen host.keep).mono ?_
  rintro ⟨_, v, _, fin, _⟩ ⟨⟨⟨at_, top, kept, rfl, df⟩, _, erased⟩, same⟩
  dsimp only at at_ top kept df same erased
  rw [tipEraseParts, low, header] at erased
  have within : Part (r 4 - 4456#64, 4280) (selectStack r) := .head (by decide)
  obtain ⟨T, gone, dropped, next, frame⟩ := state.erased within same erased bad
  refine ⟨at_.trans (by rw [u4]), rfl, T, gone, dropped, { next with
    saved := state.saved.copied host same (frame (r 4 - 64#64, 72) (by region) (by region))
      (frame (r 4 - 160#64, 16) (by region) (by region)) }, ?_, kept, df,
      frame (r 4 - 104#64, 16) (by region) (by region)⟩
  change v 4 = _
  rw [top, u4]
  bv_decide

end BtcLean.Impl.ISA.X86.Chain
