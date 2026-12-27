import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse
import BtcLean.Impl.ISA.RV64.Chain.Go.ViewIn
import BtcLean.Impl.ISA.X86.Chain.BtcdViewLoops

/-!
  # The end of the function that updates btcd's view of the block chain on x86-64

  setTip needs one element for each block of the new chain. If the array has
  room for them, it only clears the new elements. If not, it takes a larger
  array and copies the old elements. After that it stores the nodes.

  Checked claims:
  * `leads_viewStore`: the last step gives the view of the new chain.
  * `leads_viewGrown`: so does the part after the copy of the old elements.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt Fresh Given Now Slots ViewIn oldNodes old_below words_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader}
  {l₀ : List BlockHeader} {t₀ p : Word} {cap : Nat} {f g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The end of setTip, after the array has the new length. -/
theorem leads_viewStore (rt : Runtime G) {q : Nat → Word} {heap : Memory} {p' : Word}
    {cap' cost k : Nat} {n : List (Word × Nat)} (code : Linked G.p BtcdViewAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p, 8 * cap)] []
      (G.deep + 80) cost)
    (mid : Midway G 72 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p, 8 * cap)], cost, m⟩
      (r 4 + 18446744073709551536#64) G.deep
      [(p', 8 * cap'), (r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 16), (r 0 + 8#64, 24)]
      [(p', 8 * cap'), (r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 16), (r 0 + 8#64, 24),
        (r 4, 8)] n k heap)
    (kind : p' = p ∧ cap' = cap ∨ (p', 8 * cap') ∈ n)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (object : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 24))
    (array : Owned (reads G.p) (writes G.p) 8 (p', 8 * cap'))
    (apart : Apart (p', 8 * cap') (r 4 + 18446744073709551536#64, 80))
    (apart' : Apart (p', 8 * cap') (r 0 + 8#64, 24)) (apart₂ : Apart (p', 8 * cap') (r 4, 8))
    (chain : ChainAt G.base S (r 3) l) (fits : l.length ≤ cap') (few : cap' < 2 ^ 30)
    (at_ : q 6 = r 0) (node : readLE heap (r 4 + 16#64) 8 = r 3)
    (data : readLE heap (r 0 + 8#64) 8 = p')
    (size : readLE heap (r 0 + 16#64) 8 = BitVec.ofNat 64 l.length)
    (room : readLE heap (r 0 + 24#64) 8 = BitVec.ofNat 64 cap')
    (slots : Slots heap p' l.length (oldNodes S t₀ l₀)) :
    Leads G.p G.lib ⟨0x7b13c5#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ViewFillBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p, 8 * cap)] cost fun _ heap =>
          ∃ p' cap', ViewIn G.base S heap (r 0) p' (r 3) cap' l ∧ cap' < 2 ^ 30 ∧
            Owned (reads G.p) (writes G.p) 8 (p', 8 * cap') ∧
            Fresh G.base m heap [(p, 8 * cap)] (p', 8 * cap')) := by
  xgo_resume 72
  xgo_run 243
  refine leads_viewWalk rt (i := 0) code ready ?_
    (now.less (by region) (by region) (fun s mem => ⟨s, mem, fun _ hit => hit⟩) le_rfl le_rfl)
    object array apart apart' apart₂
    fits chain (Nat.zero_le _) ?_ ?_ data size
    (slots.of fun k lt => (ite_eq_right (by omega)).symm)
    (fun j lt some same k le => old_below lt some same le)
    fun u g heap' mid now slots two code => ?_
  · xgo_midway
  · simp only [↓readPut]
  · simp only [↓readPut]
    rfl
  replace data := (two.read (by region)).trans data
  replace size := (two.read (by region)).trans size
  replace room := (two.read (by region)).trans room
  clear back saved top_now base_now thread_now low_now high_now forward_now skirts still
  xgo_resume 72
  xgo_run
  xgo_return
  refine ⟨p', cap', ⟨chain, data, size, room, fits, slots⟩, few, array, ?_⟩
  rcases kind with ⟨rfl, rfl⟩ | new
  · exact now.reuse (.head _) (.head _)
  · exact (now.news new).more (List.nil_subset _)

set_option maxRecDepth 65536 in
/-- setTip has copied the old elements to a larger array at `a`. It changes the
view and stores the nodes. -/
theorem leads_viewGrown (rt : Runtime G) {q : Nat → Word} {heap : Memory} {a : Word}
    {c cost k : Nat} (code : Linked G.p BtcdViewAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p, 8 * cap)] []
      (G.deep + 80) cost)
    (mid : Midway G 72 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p, 8 * cap)], cost, m⟩
      (r 4 + 18446744073709551536#64) G.deep
      [(a, 8 * c), (r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 16), (r 0 + 8#64, 24)]
      [(a, 8 * c), (r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 16), (r 0 + 8#64, 24),
        (r 4, 8)] [(a, 8 * c)] k heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (object : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 24))
    (slice : Owned (reads G.p) (writes G.p) 8 (a, 8 * c))
    (chain : ChainAt G.base S (r 3) l) (fits : l.length ≤ c) (few : c < 2 ^ 30)
    (view : readLE heap (r 4 + 8#64) 8 = r 0) (node : readLE heap (r 4 + 16#64) 8 = r 3)
    (len : readLE heap (r 4 + 18446744073709551584#64) 8 = BitVec.ofNat 64 l.length)
    (room : readLE heap (r 4 + 18446744073709551592#64) 8 = BitVec.ofNat 64 c)
    (data : readLE heap (r 4 + 18446744073709551600#64) 8 = a)
    (slots : Slots heap a l.length (oldNodes S t₀ l₀)) :
    Leads G.p G.lib ⟨0x7b1374#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ViewFillBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p, 8 * cap)] cost fun _ heap =>
          ∃ p' cap', ViewIn G.base S heap (r 0) p' (r 3) cap' l ∧ cap' < 2 ^ 30 ∧
            Owned (reads G.p) (writes G.p) 8 (p', 8 * cap') ∧
            Fresh G.base m heap [(p, 8 * cap)] (p', 8 * cap')) := by
  have flag := rt.flag
  have whole := words_part a fits
  xgo_resume 72
  xgo_run
  xgo_meet 0x7b13b1 [1 ↦ a, 6 ↦ r 0] with v heap₁
  replace slots : Slots heap₁ a l.length _ := slots.same fun x hit =>
    (show Same (a, 8 * c) heap heap₁ by region) x (whole x hit)
  xgo_run 229
  replace slots : Slots (Btcd.RiscV.storeLE 8 heap₁ (r 0 + 8#64) a) a l.length _ :=
    slots.same fun x hit => (show Same (a, 8 * c) heap₁ _ by region) x (whole x hit)
  refine leads_viewStore rt (p' := a) (cap' := c) (n := [(a, 8 * c)]) code ready ?_
    (now.stores (by region)) (.inr (.head _)) spill object slice (by region) (by region)
    (by region) chain fits few ?_ ?_ ?_ ?_ ?_ slots
  · xgo_midway
  · assumption
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
