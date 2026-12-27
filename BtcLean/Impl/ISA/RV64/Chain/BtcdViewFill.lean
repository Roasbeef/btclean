import BtcLean.Impl.ISA.RV64.Chain.BtcdViewParts

/-!
  # The update of btcd's view of the block chain on RV64

  Checked claims:
  * `leads_viewFill`: setTip gives the view of the chain of any node, whatever
    chain the view had before.
  * `leads_viewSetTip`: SetTip does the same under the lock.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader}
  {l₀ : List BlockHeader} {t₀ v p : Word} {cap : Nat}

set_option maxRecDepth 65536 in
/-- setTip gives the view of the chain of the node at X11. -/
theorem leads_viewFill (rt : Runtime G) (copy : SliceCopy G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdViewRV64.image m)
    (type : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)] [] (G.deep + 72)
      (G.fee + 2 * (8 * (l.length + 1008))))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (object : Owned G.p.readable G.p.writable 8 (r 10 + 8#64, 24))
    (array : Owned G.p.readable G.p.writable 8 (p, 8 * cap))
    (view : ViewIn G S m (r 10) p t₀ cap l₀) (few : cap < 2 ^ 30)
    (chain : ChainAt G S (r 11) l) (small : l.length + 1008 < 2 ^ 29) :
    Leads G.p G.lib ⟨btcdRV64ViewFillBase, r, m⟩
      (Returned G ⟨btcdRV64ViewFillBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)]
        (G.fee + 2 * (8 * (l.length + 1008))) fun _ heap =>
          ∃ p' cap', ViewIn G S heap (r 10) p' (r 11) cap' l ∧ cap' < 2 ^ 30 ∧
            Owned G.p.readable G.p.writable 8 (p', 8 * cap') ∧
            Fresh G m heap [(p, 8 * cap)] (p', 8 * cap')) := by
  have data := view.data
  have size := view.size
  have room := view.room
  have fits := view.fits
  have flag := rt.flag
  go_start 72
  go_run
  obtain _ | ⟨head, rest⟩ := l
  · rw [ite_eq_left (show r 11 = 0#64 from chain)]
    go_run
    go_return
    refine ⟨p, cap, ⟨chain, ?_, ?_, ?_, Nat.zero_le _, fun _ no => absurd no (Nat.not_lt_zero _)⟩,
      few, array, ?_⟩
    · simp only [readMemory]
    · simp only [readMemory, List.length_nil]
    · simp only [readMemory]
    · refine Now.reuse (now.stores ?_ (m' := _)) (.tail _ (.tail _ (.tail _ (.head _))))
        (.tail _ (.tail _ (.tail _ (.head _))))
      region
  have node := chain.1
  have own₁ := node.own
  have shown₁ := node.shown
  have height := node.height
  rw [ite_eq_right node.some]
  go_run
  rw [List.length_cons] at small
  have paid : (head :: rest).length + 1008 = rest.length + 1009 := by simp
  rw [paid] at now ⊢
  have next : BitVec.ofNat 64 rest.length + 1#64 = BitVec.ofNat 64 (rest.length + 1) :=
    (BitVec.ofNat_add _ _).symm
  rw [height_signed (n := rest.length) (by omega), height_signed (n := cap) (by omega), next,
    height_signed (by omega), toInt_small (by omega), toInt_small (by omega)]
  refine leads_branch (fun more => ?_) fun enough => ?_
  · refine leads_viewGrow rt copy (t₀ := t₀) (l₀ := l₀) (h := rest.length)
      (c := rest.length + 1009) rfl jumps code type ?_ frame spill object array away separate0
      separate1 ?_ few chain (List.length_cons ..) small link thread ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega)
    · exact now.stores (by region)
    · exact view.same (by region) (by region)
    all_goals first
      | simp only [↓readPut]
      | simp only [readMemory]
  · refine leads_viewKeep rt (t₀ := t₀) (l₀ := l₀) (h := rest.length) jumps code ?_ frame spill
      object array away separate0 separate1 ?_ few chain (List.length_cons ..) small link
      thread ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
    · exact now.stores (by region)
    · exact view.same (by region) (by region)
    all_goals first
      | simp only [↓readPut]
      | simp only [readMemory]

set_option maxRecDepth 65536 in
/-- `SetTip` takes the lock, calls setTip and releases the lock. -/
theorem leads_viewSetTip (rt : Runtime G) (copy : SliceCopy G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdViewRV64.image m)
    (type : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 4), (r 10 + 8#64, 24), (p, 8 * cap)] []
      (G.deep + 72 + 24) (G.fee + 2 * (8 * (l.length + 1008))))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (r 10, 4)) (free : readLE m (r 10) 4 = 0#64)
    (object : Owned G.p.readable G.p.writable 8 (r 10 + 8#64, 24))
    (array : Owned G.p.readable G.p.writable 8 (p, 8 * cap))
    (view : ViewIn G S m (r 10) p t₀ cap l₀) (few : cap < 2 ^ 30)
    (chain : ChainAt G S (r 11) l) (small : l.length + 1008 < 2 ^ 29) :
    Leads G.p G.lib ⟨btcdRV64ViewSetTipBase, r, m⟩
      (Returned G ⟨btcdRV64ViewSetTipBase, r, m⟩
        [(r 2 + 8#64, 16), (r 10, 4), (r 10 + 8#64, 24), (p, 8 * cap)]
        (G.fee + 2 * (8 * (l.length + 1008))) fun _ heap =>
          ∃ p' cap', ViewIn G S heap (r 10) p' (r 11) cap' l ∧ cap' < 2 ^ 30 ∧
            Owned G.p.readable G.p.writable 8 (p', 8 * cap') ∧
            Fresh G m heap [(p, 8 * cap)] (p', 8 * cap') ∧ readLE heap (r 10) 4 = 0#64) := by
  go_start 24
  have first := now
  replace now := now
  go_run
  go_call leads_viewFill rt copy jumps code type (p := p) (cap := cap) (t₀ := t₀) (l₀ := l₀)
    (l := l) with u heap
    ⟨p', cap', view', few', array', fresh⟩
  · exact view.same (by region) (by region)
  go_run
  go_return
  exact ⟨p', cap', view'.same (by region) (by region), few', array',
    first.passed now fresh (by region) (by region), by simp only [readMemory]; decide⟩

end BtcLean.Impl.ISA.RV64.Chain
