import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.X86.Chain.Disconnect.BestCell
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Destroy
import BtcLean.Impl.ISA.X86.Chain.Disconnect.SetBestBlock

/-!
# `DisconnectBlock` after its loops

The function makes the previous block the best block of the view and returns 0.

Checked claims:

* `Walk.stamped`: the new hash of the best block changes nothing else.
* `leads_finish`: from the end of the loops to the return.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given Spells Spread Through Unused changes_copy copy_more
  copy_trans fixed_copy taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs v block index prev hp b : Word} {r : Nat → Word} {F₀ F : List (Word × Nat)} {c cap : Nat}
  {rows : List UndoRow} {coins : UtxoSet} {hash : Hash256} {whole : Nat → Nat → Prop}
  {m₀ m₁ m heap : Memory} {post : State → Prop}

/-- The view gets another best block. -/
theorem Walk.stamped (walk : Walk V r v F₀ m₀ c F coins m) (best : BestCell V)
    (ground : Ground p H r F₀ m₀) (changes : Changes [(v + 17#64, 32)] m heap)
    (undo : UndoNow p H (r 4 - 392#64) b cap rows F whole m)
    (was : UndoData p H (r 4 - 392#64) b cap rows m₁)
    (new : ∀ g ∈ undoDataRanges b cap rows, Unused H m₀ g) :
    Walk V r v F₀ m₀ c F coins heap ∧ UndoNow p H (r 4 - 392#64) b cap rows F whole heap ∧
      Frozen (user p) m heap := by
  obtain ⟨f, mem, part⟩ := best.inside walk.view
  have own : H.Owned m (v + 17#64) 32 := taken_part (V.taken walk.view f mem) part
  obtain ⟨takenIs, blockIs, -⟩ := Heap.same (H := H) changes (by simpa using own)
  have cell := best.own walk.view
  have same : Frozen (user p) m heap := fun x fixed => changes x (outside_iff.mpr
    fun q hit at_ => by
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨i, lt, eq⟩ := at_.offset
      exact fixed (eq ▸ cell.write.2 i lt))
  have step : Through H (V.room v) F [] 0 m heap := by
    refine ⟨fun x mine gap => ⟨changes x (outside_iff.mpr fun q hit at_ => ?_), takenIs ▸ mine⟩,
      fun x mine _ => takenIs ▸ mine, fun a k _ _ live _ => blockIs ▸ live,
      best.room walk.view changes⟩
    obtain rfl := List.mem_singleton.mp hit
    exact outside_iff.mp gap f (List.mem_append_left _ mem) (part x at_)
  have grown : Spread H m F F := .refl
  have mine := walk.taken ground
  have away := walk.off ground
  refine ⟨walk.step step grown (best.stamp walk.view changes) same (by simp), ?_, same⟩
  exact undo.stack_step was (fun g hit => (Unused.apart (new g hit)
    (taken_part ground.taken (by unfold disconnectStack; region : Part (disconnectStack r)
      (r 4 - 66072#64, 66080)))).symm) step grown (taken_part mine (by region))
    (fun g here => (away g here).mono_right (by region)) (by simp) (by simp)

open Classical in
/-- Changes of two ranges in two steps. -/
private theorem two_steps {q s : Word × Nat} (h : Changes [q, s] m heap) :
    ∃ mid, Changes [q] m mid ∧ Changes [s] mid heap := by
  refine ⟨fun x => if Hits q x then heap x else m x, fun x out => ?_, fun x out => ?_⟩
  · have := outside_iff.mp out q (.head _)
    simp only [this, ite_false]
  · have away := outside_iff.mp out s (.head _)
    by_cases hit : Hits q x
    · simp only [hit, ite_true]
    · simp only [hit, ite_false]
      exact h x (outside_iff.mpr (by simpa using ⟨hit, away⟩))

/-- The answer of a clean block. -/
private theorem answer_zero (x : Word) (clean : x.setWidth 8 = 1#8) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 x ^^^ 1#32))) =
      (0#32).setWidth 64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- After the loops the function sets the best block of the view to the previous block, whose
index is at `prev`, and returns 0. -/
theorem leads_finish (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (code : Linked p CoreDisconnectAMD64.image m₀) (ground : Ground p H r F₀ m₀)
    (best : BestCell V) (before : Given (user p) 8 (index + 8#64, 8))
    (beforeAt : readLE m₀ (index + 8#64) 8 = prev) (hashed : Given (user p) 8 (prev, 8))
    (hashedAt : readLE m₀ prev 8 = hp) (text : Given (user p) 1 (hp, 32))
    (spells : Spells hp hash.bytes m₀)
    (was : UndoData p H (r 4 - 392#64) b cap rows m₁)
    (new : ∀ g ∈ undoDataRanges b cap rows, Unused H m₀ g)
    (walk : Walk V r v F₀ m₀ c F coins m) (locals : Locals r fs block index v m₀ m)
    (undo : UndoNow p H (r 4 - 392#64) b cap rows F (fun k _ => k < 0) m)
    {u : Nat → Word} {f : Flags} (u4 : u 4 = r 4 - 456#64) (u5 : u 5 = r 4 - 8#64)
    (u13 : (u 13).setWidth 8 = 1#8) (df : Forward u)
    (done : ∀ q g out, Walk V r v F₀ m₀ c F coins out → Spells (v + 17#64) hash.bytes out →
      q 4 = r 4 + 8#64 → Keeps saved q r → Forward q → q 0 = 0#64 →
      Leads p lib ⟨readLE m₀ (r 4) 8, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 682#64, u, f, m, fs⟩ post := by
  have stack := ground.stack
  unfold disconnectStack at stack
  have indexAt := locals.index
  have viewAt := locals.view
  have beforeNow : readLE m (index + 8#64) 8 = prev :=
    (read_copied (fixed_copy (p := user p) walk.same before.fixed)).trans beforeAt
  have hashedNow : readLE m prev 8 = hp :=
    (read_copied (fixed_copy (p := user p) walk.same hashed.fixed)).trans hashedAt
  have beforeShown : Shown (reads p) 8 (index + 8#64, 8) := before.shown
  have hashedShown : Shown (reads p) 8 (prev, 8) := hashed.shown
  have textShown : Shown (reads p) 1 (hp, 32) := text.shown
  have real : hp ≠ 0#64 := host.live (by region)
  have textOff : Apart (r 4 - 66072#64, 66072) (hp, 32) := fun x hit other => by
    obtain ⟨i, lt, eq⟩ := hit.offset
    exact text.fixed x other (eq ▸ stack.write.2 i lt)
  have code' := (code.frozen walk.same) .disconnectBlock
  x_run code'
  rw [ite_eq_right real]
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 200#64, 32), (r 4 - 464#64, 8)] m mid ∧
    (readLE mid (r 4 - 200#64) 8 = readLE m hp 8 ∧
      readLE mid (r 4 - 192#64) 8 = readLE m (hp + 8#64) 8 ∧
      readLE mid (r 4 - 184#64) 8 = readLE m (hp + 16#64) 8 ∧
      readLE mid (r 4 - 176#64) 8 = readLE m (hp + 24#64) 8) ∧
    readLE mid (r 4 - 464#64) 8 = 4158955#64)
    ⟨by region, ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact⟩ ?_
  rintro mid ⟨stores, ⟨one, two, three, four⟩, ret⟩
  have copied : Copy m mid (r 4 - 200#64) hp 32 := by
    have step0 : Copy m mid (r 4 - 200#64) hp 0 := fun i lt => absurd lt (Nat.not_lt_zero i)
    have step1 := copy_more step0 (k := 8) (by simpa using one)
    have step2 := copy_more step1 (k := 8) (by
      rwa [show r 4 - 200#64 + BitVec.ofNat 64 (0 + 8) = r 4 - 192#64 by bv_omega])
    have step3 := copy_more step2 (k := 8) (by
      rwa [show r 4 - 200#64 + BitVec.ofNat 64 (0 + 8 + 8) = r 4 - 184#64 by bv_omega])
    exact copy_more step3 (k := 8) (by
      rwa [show r 4 - 200#64 + BitVec.ofNat 64 (0 + 8 + 8 + 8) = r 4 - 176#64 by bv_omega])
  obtain ⟨walk1, undo1, same1⟩ := walk.writes ground stores (by
      unfold disconnectStack
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨by region, by region⟩) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨by region, by region⟩) undo was new
  have kept1 : ∀ (a : Word) (n : Nat), Apart (r 4 - 200#64, 32) (a, n) →
      Apart (r 4 - 464#64, 8) (a, n) → Copy m mid a a n := fun a n x y =>
    changes_copy stores (List.forall_mem_cons.mpr ⟨x, List.forall_mem_singleton.mpr y⟩)
  have locals1 := locals.kept (kept1 _ _ (by region) (by region))
    (kept1 _ _ (by region) (by region)) (kept1 _ _ (by region) (by region))
    (kept1 _ _ (by region) (by region))
  obtain ⟨g, inside, part⟩ := best.inside walk1.view
  have cell := best.own walk1.view
  have mine := walk1.taken ground
  have cellOff : Apart (v + 17#64, 32) (r 4 - 66072#64, 66080) :=
    (walk1.off ground g inside).mono part
  have cellOwn : H.Owned mid (v + 17#64) 32 := taken_part (V.taken walk1.view g inside) part
  suffices go : ∀ (w : Nat → Word) (g' : Flags), w 4 = r 4 - 464#64 → w 6 = r 4 - 200#64 →
      w 7 = v → w 5 = r 4 - 8#64 → w 13 = u 13 → Forward w →
      Leads p lib ⟨6943696#64, w, g', mid, fs⟩ post from
    go _ _ (by simp only [↓readPut]; bv_omega) (by simp only [↓readPut]; bv_omega) rfl u5 rfl df
  intro w g' w4 w6 w7 w5 w13 wdf
  refine leads_handed (leads_setBestBlock (H := H) host code walk1.same ?_ wdf ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_) host.keep fun q g' out top kept qdf _ back same2 => ?_
  · rw [w4, ret, canonical_literal (by decide)]
    trivial
  · rw [w4]
    region
  · rw [w4]
    region
  · rw [w7]
    exact cell
  · rw [w6]
    region
  · rw [w4]
    exact taken_part mine (by region)
  · rw [w7]
    exact cellOwn
  · rw [w4, w7]
    exact (cellOff.mono_right (by region)).symm
  · rw [w4, w6]
    region
  · rw [w6, w7]
    exact cellOff.mono_right (by region)
  rw [w4, w6, w7] at back
  rw [w4, ret]
  obtain ⟨stores2, copied2⟩ := back
  obtain ⟨mid2, first, second⟩ := two_steps stores2
  obtain ⟨walk2, undo2, same3⟩ := walk1.stamped best ground first undo1 was new
  obtain ⟨walk3, undo3, same4⟩ := walk2.stored ground second (by unfold disconnectStack; region)
    (by region) undo2 was new
  have kept2 : ∀ (a : Word) (n : Nat), Part (a, n) (r 4 - 66072#64, 66080) →
      Apart (r 4 - 464#64 - 24#64, 24) (a, n) → Copy mid out a a n := fun a n x y =>
    changes_copy stores2 (List.forall_mem_cons.mpr ⟨cellOff.mono_right x,
      List.forall_mem_singleton.mpr y⟩)
  have locals3 := locals1.kept (kept2 _ _ (by region) (by region))
    (kept2 _ _ (by region) (by region)) (kept2 _ _ (by region) (by region))
    (kept2 _ _ (by region) (by region))
  have hashNow : Spells (v + 17#64) hash.bytes out := fun i lt => by
    have short : hash.bytes.length = 32 := by rw [Hash256.bytes, Hash256.length_val]
    have fixed := fixed_copy (p := user p) walk.same text.fixed
    exact ((copied2 i (by omega)).trans ((copied i (by omega)).trans (fixed i (by omega)))).trans
      (spells i lt)
  have q4 : q 4 = r 4 - 456#64 := by
    rw [top, w4]
    bv_omega
  have q5 : q 5 = r 4 - 8#64 := (kept 5 (by decide)).trans w5
  have q13 : q 13 = u 13 := (kept 13 (by decide)).trans w13
  have code'' := (code.frozen walk3.same) .disconnectBlock
  x_run code'' 1065
  rw [answer_zero (u 13) u13]
  refine leads_destroy host cover code ground walk3 locals3 was new undo3 q4 q5 qdf rfl
    fun q' g'' last walk4 view top' kept' qdf' q0 => done q' g'' last walk4 (fun i lt => ?_) top'
      kept' qdf' q0
  have short : hash.bytes.length = 32 := by rw [Hash256.bytes, Hash256.length_val]
  obtain ⟨j, small, eq⟩ := (part _
    (hits_offset (a := v + 17#64) (n := 32) (i := i) (by omega))).offset
  exact (congrArg last eq).symm.trans ((view g inside j small).trans
    ((congrArg out eq).trans (hashNow i lt)))

end BtcLean.Impl.ISA.X86.Chain
