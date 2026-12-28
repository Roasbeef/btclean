import BtcLean.Impl.ISA.RV64.Chain.BtcdViewLoops
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse
import BtcLean.Impl.ISA.RV64.Chain.Go.SliceCopy
import BtcLean.Impl.ISA.RV64.Chain.Go.ViewIn

/-!
  # The parts of the function that updates btcd's view of the block chain on RV64

  setTip needs one element for each block of the new chain. If the array has
  room for them, it only clears the new elements. If not, it takes a larger
  array and copies the old elements. After that it stores the nodes.

  Checked claims:
  * `leads_viewStore`: the end of the function gives the view of the new chain.
  * `leads_viewKeep`: so does the part for an array with enough room.
  * `leads_viewCopy`, `leads_viewGrow`: so does the part for a larger array.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader}
  {l₀ : List BlockHeader} {t₀ v p : Word} {cap : Nat}

set_option maxRecDepth 65536 in
/-- The end of setTip, after the array has the new length. -/
theorem leads_viewStore (rt : Runtime G) {q : Nat → Word} {heap : Memory} {p' : Word}
    {cap' cost : Nat} {n : List (Word × Nat)}
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdViewRV64.image heap)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)], cost, m⟩
      (r 2 + 18446744073709551544#64) (G.deep + 0)
      [(p', 8 * cap'), (r 2 + 18446744073709551544#64, 72), (r 10 + 8#64, 24)]
      [(p', 8 * cap'), (r 2 + 18446744073709551544#64, 72), (r 10 + 8#64, 24)] n 0 heap)
    (kind : p' = p ∧ cap' = cap ∨ (p', 8 * cap') ∈ n)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551544#64, 72))
    (object : Owned G.p.readable G.p.writable 8 (r 10 + 8#64, 24))
    (array : Owned G.p.readable G.p.writable 8 (p', 8 * cap'))
    (apart : Apart (p', 8 * cap') (r 2 + 18446744073709551544#64, 72))
    (apart' : Apart (p', 8 * cap') (r 10 + 8#64, 24))
    (apart₂ : Apart (r 2 + 18446744073709551544#64, 72) (r 10 + 8#64, 24))
    (chain : ChainAt G S (r 11) l) (fits : l.length ≤ cap') (few : cap' < 2 ^ 30)
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : q 2 = r 2 + 18446744073709551544#64) (thread : q 27 = G.thread) (at_ : q 6 = r 10)
    (node : q 11 = r 11)
    (back_ : readLE heap (r 2 + 18446744073709551544#64) 8 = r 1)
    (data : readLE heap (r 10 + 8#64) 8 = p')
    (size : readLE heap (r 10 + 16#64) 8 = BitVec.ofNat 64 l.length)
    (room : readLE heap (r 10 + 24#64) 8 = BitVec.ofNat 64 cap')
    (slots : Slots heap p' l.length (oldNodes S t₀ l₀)) :
    Leads G.p G.lib ⟨0x2e8c4a#64, q, heap⟩
      (Returned G ⟨btcdRV64ViewFillBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)]
        cost fun _ heap =>
          ∃ p' cap', ViewIn G S heap (r 10) p' (r 11) cap' l ∧ cap' < 2 ^ 30 ∧
            Owned G.p.readable G.p.writable 8 (p', 8 * cap') ∧
            Fresh G m heap [(p, 8 * cap)] (p', 8 * cap')) := by
  refine leads_viewWalk rt (i := 0) jumps code now frame object array apart apart' apart₂ fits chain
    (Nat.zero_le _) top thread at_ node data size
    (slots.of fun k lt => (ite_eq_right (by omega)).symm)
    (fun j lt some same k le => old_below lt some same le)
    fun u out top thread now slots one two code => ?_
  replace back_ := (one.read (by region)).trans back_
  replace data := (two.read (by region)).trans data
  replace size := (two.read (by region)).trans size
  replace room := (two.read (by region)).trans room
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_return
  refine ⟨p', cap', ⟨chain, data, size, room, fits, slots⟩, few, array, ?_⟩
  rcases kind with ⟨rfl, rfl⟩ | new
  · exact now.reuse (.head _) (.head _)
  · exact (now.news new).more (List.nil_subset _)

--GROW
set_option maxRecDepth 65536 in
/-- setTip has a new array at `a`. It copies the old one and changes the view. -/
theorem leads_viewCopy (rt : Runtime G) (copy : SliceCopy G) {q : Nat → Word} {heap : Memory}
    {a : Word} {h c cost : Nat} (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdViewRV64.image heap)
    (type : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)], cost, m⟩
      (r 2 + 18446744073709551544#64) G.deep
      [(a, 8 * c), (r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16), (r 10 + 8#64, 24),
        (p, 8 * cap)]
      [(a, 8 * c), (r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16), (r 10 + 8#64, 24),
        (p, 8 * cap)] [(a, 8 * c)] 0 heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551544#64, 72))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (object : Owned G.p.readable G.p.writable 8 (r 10 + 8#64, 24))
    (array : Owned G.p.readable G.p.writable 8 (p, 8 * cap))
    (slice : Owned G.p.readable G.p.writable 8 (a, 8 * c))
    (away : Away (r 2 + 18446744073709551544#64, 72)
      [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)])
    (separate₀ : Away (r 2 + 8#64, 16) [(r 10 + 8#64, 24), (p, 8 * cap)])
    (_separate₁ : Away (r 10 + 8#64, 24) [(p, 8 * cap)])
    (off : Away (a, 8 * c) [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16),
      (r 10 + 8#64, 24), (p, 8 * cap)])
    (view : ViewIn G S heap (r 10) p t₀ cap l₀) (chain : ChainAt G S (r 11) l)
    (long : l.length = h + 1) (small : c < 2 ^ 29) (more : cap < h + 1) (above : h + 1 ≤ c)
    (zeros : Zeros heap a (8 * c)) (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : q 2 = r 2 + 18446744073709551544#64) (thread : q 27 = G.thread) (at_ : q 10 = a)
    (back_ : readLE heap (r 2 + 18446744073709551544#64) 8 = r 1)
    (saved₁ : readLE heap (r 2 + 8#64) 8 = r 10) (saved : readLE heap (r 2 + 16#64) 8 = r 11)
    (len : readLE heap (r 2 + 18446744073709551592#64) 8 = BitVec.ofNat 64 (h + 1))
    (room' : readLE heap (r 2 + 18446744073709551600#64) 8 = BitVec.ofNat 64 c) :
    Leads G.p G.lib ⟨0x2e8bda#64, q, heap⟩
      (Returned G ⟨btcdRV64ViewFillBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)]
        cost fun _ heap =>
          ∃ p' cap', ViewIn G S heap (r 10) p' (r 11) cap' l ∧ cap' < 2 ^ 30 ∧
            Owned G.p.readable G.p.writable 8 (p', 8 * cap') ∧
            Fresh G m heap [(p, 8 * cap)] (p', 8 * cap')) := by
  have data := view.data
  have size := view.size
  have fits := view.fits
  have flag := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  have own : Within S.I (0x55bd20#64, 48) := type.own
  have size₁ : readLE S.start 0x55bd20#64 8 = 8#64 := type.read 0 8 8 (by decide)
  have part := words_part p fits
  have part' := words_part a (show l₀.length ≤ c by omega)
  have source := words_shown array.toShown fits
  have target := words_owned slice (show l₀.length ≤ c by omega)
  go_run
  go_call copy _ _ _ 8 l₀.length (h + 1) with u mem copied
  have slots : Slots mem a (h + 1) (oldNodes S t₀ l₀) := by
    refine view.old.grow copied (by region) (n := h + 1) ?_ ?_ ?_
    · exact fun i lt => ((show Same (a, 8 * c) heap _ by region).byte (by omega)).trans
        (zeros i (by omega))
    · exact fun k le => ite_eq_right (by omega)
    · intro k lt le
      have inner := word_part a (show k < c by omega)
      have off := slot_above (p := a) lt le (by omega)
      region
  have whole := words_part a above
  go_run
  go_meet 0x2e8c28 [2, 6 ↦ r 10, 7 ↦ a, 27] with v₁ mem₁
  replace slots : Slots mem₁ a (h + 1) _ := slots.same fun x hit =>
    (show Same (a, 8 * c) mem mem₁ by region) x (whole x hit)
  go_run 226
  replace slots : Slots (Btcd.RiscV.storeLE 8 mem₁ (r 10 + 8#64) a) a (h + 1) _ := slots.same
    fun x hit => (show Same (a, 8 * c) mem₁ _ by region) x (whole x hit)
  refine leads_viewStore rt (p' := a) (cap' := c) (n := [(a, 8 * c)]) jumps code
    ((now.stores (by region)).less (by region) (by region) (by region) le_rfl le_rfl)
    (.inr (.head _)) frame object slice (by region) (by region) (by region) chain (by omega)
    (by omega) link thread' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [long]; exact slots)
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [readMemory]
  · simp only [readMemory]
  · rw [long]
    simp only [readMemory]
  · simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The part of setTip that takes a larger array. -/
theorem leads_viewGrow (rt : Runtime G) (copy : SliceCopy G) {q : Nat → Word} {heap : Memory}
    {h c : Nat} (big : c = h + 1009)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdViewRV64.image heap)
    (type : Constant S btcdRV64NodePointerTypeBase btcdRV64NodePointerType)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)],
        G.fee + 2 * (8 * c), m⟩ (r 2 + 18446744073709551544#64) G.deep
      [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)]
      [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)] []
      (G.fee + 2 * (8 * c)) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551544#64, 72))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (object : Owned G.p.readable G.p.writable 8 (r 10 + 8#64, 24))
    (array : Owned G.p.readable G.p.writable 8 (p, 8 * cap))
    (away : Away (r 2 + 18446744073709551544#64, 72)
      [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)])
    (separate₀ : Away (r 2 + 8#64, 16) [(r 10 + 8#64, 24), (p, 8 * cap)])
    (separate₁ : Away (r 10 + 8#64, 24) [(p, 8 * cap)])
    (view : ViewIn G S heap (r 10) p t₀ cap l₀) (_few : cap < 2 ^ 30)
    (chain : ChainAt G S (r 11) l) (long : l.length = h + 1) (small : c < 2 ^ 29)
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : q 2 = r 2 + 18446744073709551544#64) (thread : q 27 = G.thread) (at_ : q 10 = r 10)
    (_node : q 11 = r 11) (back_ : readLE heap (r 2 + 18446744073709551544#64) 8 = r 1)
    (saved : readLE heap (r 2 + 16#64) 8 = r 11)
    (len : q 6 = BitVec.ofNat 64 (h + 1)) (len' : q 5 = BitVec.ofNat 64 h) (more : cap < h + 1) :
    Leads G.p G.lib ⟨0x2e8bbc#64, q, heap⟩
      (Returned G ⟨btcdRV64ViewFillBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)]
        (G.fee + 2 * (8 * c)) fun _ heap =>
          ∃ p' cap', ViewIn G S heap (r 10) p' (r 11) cap' l ∧ cap' < 2 ^ 30 ∧
            Owned G.p.readable G.p.writable 8 (p', 8 * cap') ∧
            Fresh G m heap [(p, 8 * cap)] (p', 8 * cap')) := by
  have data := view.data
  have size := view.size
  have room := view.room
  have fits := view.fits
  have flag := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  go_run
  have own : Within S.I (0x55bd20#64, 48) := type.own
  have size₁ : readLE S.start 0x55bd20#64 8 = 8#64 := type.read 0 8 8 (by decide)
  have next' : BitVec.ofNat 64 h + 1009#64 = BitVec.ofNat 64 c := by
    rw [big]
    exact (BitVec.ofNat_add _ _).symm
  rw [next', height_signed (by omega), height_signed (by omega)] at jumps code ⊢
  go_call rt.makeSlice _ _ _ 8 (h + 1) c 8 with u mem
    ⟨fresh, slice, zeros⟩
  have off : Away (u 10, 8 * c) [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16),
      (r 10 + 8#64, 24), (p, 8 * cap)] := by region
  refine leads_viewCopy rt copy (c := c) (h := h) (t₀ := t₀) (l₀ := l₀) jumps code type
    (now.less (by region) (by region) (by region) le_rfl (Nat.zero_le _)) frame spill object array
    slice away separate₀ separate₁ off (view.same (by region) (by region)) chain long small more
    (by omega) (fun i lt => zeros i (by simpa using lt)) link thread' ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · assumption
  · assumption
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The part of setTip for an array that is large enough. -/
theorem leads_viewKeep (rt : Runtime G) {q : Nat → Word} {heap : Memory} {h : Nat}
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdViewRV64.image heap)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)],
        G.fee + 2 * (8 * (h + 1009)), m⟩ (r 2 + 18446744073709551544#64) G.deep
      [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)]
      [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)] []
      (G.fee + 2 * (8 * (h + 1009))) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551544#64, 72))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (object : Owned G.p.readable G.p.writable 8 (r 10 + 8#64, 24))
    (array : Owned G.p.readable G.p.writable 8 (p, 8 * cap))
    (away : Away (r 2 + 18446744073709551544#64, 72)
      [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)])
    (separate₀ : Away (r 2 + 8#64, 16) [(r 10 + 8#64, 24), (p, 8 * cap)])
    (separate₁ : Away (r 10 + 8#64, 24) [(p, 8 * cap)])
    (view : ViewIn G S heap (r 10) p t₀ cap l₀) (few : cap < 2 ^ 30)
    (chain : ChainAt G S (r 11) l) (long : l.length = h + 1) (small : h + 1009 < 2 ^ 29)
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : q 2 = r 2 + 18446744073709551544#64) (thread : q 27 = G.thread) (at_ : q 10 = r 10)
    (_node : q 11 = r 11) (back_ : readLE heap (r 2 + 18446744073709551544#64) 8 = r 1)
    (saved : readLE heap (r 2 + 16#64) 8 = r 11)
    (len : q 6 = BitVec.ofNat 64 (h + 1)) (len' : q 8 = BitVec.ofNat 64 (h + 1))
    (space : q 7 = BitVec.ofNat 64 cap) (enough : h + 1 ≤ cap) :
    Leads G.p G.lib ⟨0x2e8ba8#64, q, heap⟩
      (Returned G ⟨btcdRV64ViewFillBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)]
        (G.fee + 2 * (8 * (h + 1009))) fun _ heap =>
          ∃ p' cap', ViewIn G S heap (r 10) p' (r 11) cap' l ∧ cap' < 2 ^ 30 ∧
            Owned G.p.readable G.p.writable 8 (p', 8 * cap') ∧
            Fresh G m heap [(p, 8 * cap)] (p', 8 * cap')) := by
  have data := view.data
  have size := view.size
  have room := view.room
  have fits := view.fits
  have flag := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  go_run
  rw [height_signed (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, ite_eq_right (by omega)]
  go_run 310
  refine leads_viewClear (S := S) rt (c := h + 1) (i := l₀.length) (f := oldNodes S t₀ l₀)
    (p := p) (v := r 10) (cap := cap) (d := 0) (n := []) (e := r 2 + 8#64)
    (sp := r 2 + 18446744073709551544#64)
    (A := ⟨r 2, [(r 2 + 8#64, 16), (r 10 + 8#64, 24), (p, 8 * cap)],
      G.fee + 2 * (8 * (h + 1009)), m⟩) jumps code ?_ frame object array
    (by region) (by region) (by region) spill (by region) (by omega) few fits ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
    fun q' heap' top thread at_ now' slots one three two jumps code => ?_
  · exact (now.stores (by region)).less (by region) (by region) (by region) le_rfl (Nat.zero_le _)
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [readMemory]
  · simp only [readMemory]
  · exact view.old.same fun x hit => (show Same (p, 8 * cap) heap _ by region) x
      (words_part p fits x hit)
  · exact fun k le => ite_eq_right (by omega)
  replace saved := (three.read (a := r 2 + 16#64) (by region)).trans
    ((show Same (r 2 + 8#64, 16) heap _ by region).read (by region) |>.trans saved)
  replace back_ := (one.read (by region)).trans ((show Same (r 2 + 18446744073709551544#64, 72)
    heap _ by region).read (by region) |>.trans back_)
  replace room := (two.read (by region)).trans ((show Same (r 10 + 24#64, 8) heap _ by region).read
    (by region) |>.trans room)
  replace data := (two.read (by region)).trans ((show Same (r 10 + 8#64, 8) heap _ by region).read
    (by region) |>.trans data)
  replace size : readLE heap' (r 10 + 16#64) 8 = BitVec.ofNat 64 (h + 1) :=
    (two.read (by region)).trans (by simp only [readMemory])
  have still := now'.world.still
  have skirts := now'.skirts
  go_run 226
  refine leads_viewStore rt (p' := p) (cap' := cap) (n := []) jumps code
    (now'.less (by region) (by region) (by region) le_rfl le_rfl) (.inl ⟨rfl, rfl⟩) frame object
    array (by region) (by region) (by region) chain (by omega) few link thread' ?_ ?_ ?_ ?_ back_
    data (by rw [long]; exact size) room (by rw [long]; exact slots)
  all_goals simp only [↓readPut]

end BtcLean.Impl.ISA.RV64.Chain
