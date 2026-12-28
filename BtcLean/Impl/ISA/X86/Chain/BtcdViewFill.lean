import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.X86.Chain.BtcdViewStore
import BtcLean.Impl.ISA.X86.Chain.Go.SliceCopy

/-!
  # The update of btcd's view of the block chain on x86-64

  Checked claims:
  * `leads_viewFill`: setTip gives the view of the chain of any node, whatever
    chain the view had before.
  * `leads_viewSetTip`: SetTip does the same under the lock.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (ChainAt Constant Fresh Given Now Slots ViewIn oldNodes slot_above word_part words_owned
    words_part words_shown)
open BtcLean.Impl.ISA.RV64.Chain (height_signed)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader}
  {l₀ : List BlockHeader} {t₀ p : Word} {cap : Nat} {f : Flags} {fs : Word}

private theorem signed_small {n : Nat} (low : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [← narrow_ofNat]
  exact height_signed low

set_option maxRecDepth 65536 in
/-- setTip gives the view of the chain of the node at RBX. -/
theorem leads_viewFill (rt : Runtime G) (copy : SliceCopy G)
    (code : Linked G.p BtcdViewAMD64.image m)
    (type : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p, 8 * cap)] [] (G.deep + 80)
      (G.fee + 2 * (8 * (l.length + 1008))))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (object : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 24))
    (array : Owned (reads G.p) (writes G.p) 8 (p, 8 * cap))
    (view : ViewIn G.base S m (r 0) p t₀ cap l₀) (few : cap < 2 ^ 30)
    (chain : ChainAt G.base S (r 3) l) (small : l.length + 1008 < 2 ^ 29) :
    Leads G.p G.lib ⟨btcdAMD64ViewFillBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ViewFillBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p, 8 * cap)]
        (G.fee + 2 * (8 * (l.length + 1008))) fun _ heap =>
          ∃ p' cap', ViewIn G.base S heap (r 0) p' (r 3) cap' l ∧ cap' < 2 ^ 30 ∧
            Owned (reads G.p) (writes G.p) 8 (p', 8 * cap') ∧
            Fresh G.base m heap [(p, 8 * cap)] (p', 8 * cap')) := by
  have data := view.data
  have size := view.size
  have room := view.room
  have fits := view.fits
  have flag := rt.flag
  xgo_start 72
  xgo_run
  obtain _ | ⟨head, rest⟩ := l
  · rw [ite_eq_left (show r 3 = 0#64 from chain)]
    xgo_run
    xgo_return
    refine ⟨p, cap, ⟨chain, ?_, ?_, ?_, Nat.zero_le _, fun _ no => absurd no (Nat.not_lt_zero _)⟩,
      few, array, ?_⟩
    · simp only [readMemory]
    · simp only [readMemory, List.length_nil]
    · simp only [readMemory]
    · refine RV64.Go.Now.reuse (now.stores ?_ (m' := _))
        (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.head _))))
      region
  have node := chain.1
  have own₁ := node.own
  have shown₁ : Shown (reads G.p) _ _ := node.shown
  have height := node.height
  rw [ite_eq_right node.some]
  xgo_run
  rw [List.length_cons] at small
  have paid : (head :: rest).length + 1008 = rest.length + 1009 := by simp
  rw [paid] at now ready ⊢
  have next : BitVec.ofNat 64 rest.length + 1#64 = BitVec.ofNat 64 (rest.length + 1) :=
    (BitVec.ofNat_add _ _).symm
  simp only [narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega), next,
    wide_small (show rest.length + 1 < 2 ^ 32 by omega)]
  rw [toInt_small32 (by omega), toInt_small32 (by omega)]
  have own₂ : Within S.I (0xa7f520#64, 48) := type.own
  have size₂ : readLE S.start 0xa7f520#64 8 = 8#64 := type.read 0 8 8 (by decide)
  refine leads_branch (fun more => ?_) fun enough => ?_
  · have sum : BitVec.ofNat 32 rest.length + 1009#32 = BitVec.ofNat 32 (rest.length + 1009) :=
      (BitVec.ofNat_add _ _).symm
    xgo_run
    simp only [narrow_ofNat, sum, wide_small (show rest.length + 1009 < 2 ^ 32 by omega),
      signed_small (show rest.length + 1009 < 2 ^ 31 by omega),
      signed_small (show rest.length + 1 < 2 ^ 31 by omega)] at code ⊢
    xgo_call rt.makeSlice _ _ _ _ _ 8 (rest.length + 1) (rest.length + 1009) 8 with u heap
      ⟨fresh, slice, zeros⟩
    have part := words_part p fits
    have part' := words_part (u 0) (show l₀.length ≤ rest.length + 1009 by omega)
    have source : Shown (reads G.p) _ _ := words_shown array.toShown fits
    have target := words_owned slice (show l₀.length ≤ rest.length + 1009 by omega)
    replace view : ViewIn G.base S heap (r 0) p t₀ cap l₀ := view.same (by region) (by region)
    xgo_run
    xgo_call copy _ _ _ _ _ 8 l₀.length (rest.length + 1) with v mem copied
    have slots : Slots mem (u 0) (rest.length + 1) (oldNodes S t₀ l₀) := by
      refine view.old.grow copied (by region) (n := rest.length + 1) ?_ ?_ ?_
      · exact fun i lt => ((show Same (u 0, 8 * (rest.length + 1009)) heap _ by region).byte
          (by omega)).trans (zeros i (by omega))
      · exact fun k le => ite_eq_right (by omega)
      · intro k lt le
        have inner := word_part (u 0) (show k < rest.length + 1009 by omega)
        have off := slot_above (p := u 0) lt le (by omega)
        region
    refine leads_viewGrown rt (a := u 0) (c := rest.length + 1009) (g := _) code ready ?_
      (now.less (by region) (by region) (by region) le_rfl le_rfl) spill object slice chain
      (by rw [List.length_cons]; omega) (by omega) ?_ ?_ ?_ ?_ ?_ slots
    · xgo_midway
    all_goals simp only [readMemory, List.length_cons]
  · xgo_run
    rw [narrow_ofNat, signed_small (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      ite_eq_right (by omega)]
    xgo_run 323
    refine leads_viewClear rt (a := rest.length + 1) (i := l₀.length) (f := oldNodes S t₀ l₀)
      (p := p) (cap := cap) (k := 0) (n := []) code ready ?_ ?_ object array (by region) (by region)
      (by region) (by region) (by omega) few fits ?_ ?_ ?_ ?_ ?_ ?_ ?_
      fun q g heap mid at_ now slots three two code => ?_
    · xgo_midway
    · exact (now.stores (by region)).less (by region) (by region) (by region) le_rfl
        (Nat.zero_le _)
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [readMemory]
    · simp only [readMemory]
    · exact view.old.same fun x hit => (show Same (p, 8 * cap) m _ by region) x
        (words_part p fits x hit)
    · exact fun k le => ite_eq_right (by omega)
    refine leads_viewStore rt (p' := p) (cap' := cap) (n := []) code ready mid now
      (.inl ⟨rfl, rfl⟩) spill object array (by region) (by region) (by region) chain
      (by rw [List.length_cons]; omega) few at_ ?_ ?_ ?_ ?_ slots
    · exact (three.read (by region)).trans (by simp only [readMemory])
    · exact (two.read (by region)).trans (by simp only [readMemory])
    · exact (two.read (by region)).trans (by simp only [readMemory, List.length_cons])
    · exact (two.read (by region)).trans (by simp only [readMemory])

set_option maxRecDepth 65536 in
/-- `SetTip` takes the lock, calls setTip and releases the lock. -/
theorem leads_viewSetTip (rt : Runtime G) (copy : SliceCopy G)
    (code : Linked G.p BtcdViewAMD64.image m)
    (type : Constant S btcdAMD64NodePointerTypeBase btcdAMD64NodePointerType)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 4), (r 0 + 8#64, 24), (p, 8 * cap)] []
      (G.deep + 80 + 32) (G.fee + 2 * (8 * (l.length + 1008))))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0, 4)) (free : readLE m (r 0) 4 = 0#64)
    (object : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 24))
    (array : Owned (reads G.p) (writes G.p) 8 (p, 8 * cap))
    (view : ViewIn G.base S m (r 0) p t₀ cap l₀) (few : cap < 2 ^ 30)
    (chain : ChainAt G.base S (r 3) l) (small : l.length + 1008 < 2 ^ 29) :
    Leads G.p G.lib ⟨btcdAMD64ViewSetTipBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ViewSetTipBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0, 4), (r 0 + 8#64, 24), (p, 8 * cap)]
        (G.fee + 2 * (8 * (l.length + 1008))) fun _ heap =>
          ∃ p' cap', ViewIn G.base S heap (r 0) p' (r 3) cap' l ∧ cap' < 2 ^ 30 ∧
            Owned (reads G.p) (writes G.p) 8 (p', 8 * cap') ∧
            Fresh G.base m heap [(p, 8 * cap)] (p', 8 * cap') ∧
            readLE heap (r 0) 4 = 0#64) := by
  xgo_start 24
  have first := now
  replace now := now
  xgo_run
  xgo_call leads_viewFill rt copy code type (p := p) (cap := cap) (t₀ := t₀) (l₀ := l₀)
    (l := l) with u heap
    ⟨p', cap', view', few', array', fresh⟩
  · exact view.same (by region) (by region)
  xgo_run
  xgo_return
  exact ⟨p', cap', view'.same (by region) (by region), few', array',
    first.passed now fresh (by region) (by region), by simp only [readMemory]; decide⟩

end BtcLean.Impl.ISA.X86.Chain
