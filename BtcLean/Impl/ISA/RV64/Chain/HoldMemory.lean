import BtcLean.Impl.ISA.RV64.Chain.HoldRun

/-!
  # New objects in a reorganization

  Checked claims:
  * `HoldRun.growSized`: a call returns a new object. The function owns it.
  * `HoldRun.grow`: the same for a size that is known before the call.
  * `HoldRun.object`: `newobject` returns a zeroed object.
  * `HoldRun.objectNear`: it changes only eight bytes of the space for arguments.
  * `HoldRun.slice`: `makeslice` returns zeroed elements.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n rs : List (Word × Nat)} {s : BestStore} {t pc at_ : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k size al : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop}

/-- The function goes on behind a call that returns a new object at X10. The size of the object
depends on the results. -/
theorem HoldRun.growSized {size : (Nat → Word) → Nat}
    (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ rs k fun q' heap =>
      Fresh G m heap [] (q' 10, size q') ∧ out q' heap))
    (wide : Covered rs f) (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap →
      HoldRun G V C S H ((q' 10, size q') :: f) ((q' 10, size q') :: n) s t l W c depth (e - k) q'
        heap →
      Spares f rs m heap → Frozen G.p m heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post := by
  have lock := run.index.lock
  have free := run.index.free
  obtain ⟨one, two, three, far⟩ := run.fixed wide
  have left {rs : List (Word × Nat)} {K : List (Word × Nat)}
      (sub : Covered rs (holdRanges H.i H.v f)) : Covered rs (holdRanges H.i H.v f ++ K) :=
    fun r mem => by
      obtain ⟨u, at_, part⟩ := sub r mem
      exact ⟨u, List.mem_append_left _ at_, part⟩
  have wide' : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := wide r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have self {v : List (Word × Nat)} : Covered v v := fun r mem => ⟨r, mem, .refl⟩
  refine leads_keep run.now run.pool call .refl run.top run.thread wide' (left wide') (left self)
    cheap fun q' heap top thread was now _ spares ⟨pool, bytes, new, result⟩ frozen => ?_
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) (away : Away r rs) :
      Same r m heap := fun x hit => spares r mem x hit
    (outside_iff.mpr fun u one other => away u one x hit other)
  have grown := Now.grow (r := (q' 10, size q')) was now new fun _ mem => nomatch mem
  have apart : Away (q' 10, size q') (holdRanges H.i H.v f ++ H.kept) :=
    was.away new self fun _ mem => nomatch mem
  have third : Same (H.v, 32) m heap :=
    same (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) three
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  have away {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f) : Apart (q' 10, size q') r :=
    apart r (List.mem_append_left _ mem)
  have old := List.pairwise_cons.mp run.apart
  have old' := List.pairwise_cons.mp old.2
  have old'' := List.pairwise_cons.mp old'.2
  have swap (r : Word × Nat) (mem : r ∈ holdRanges H.i H.v ((q' 10, size q') :: f)) :
      r = (q' 10, size q') ∨ r ∈ holdRanges H.i H.v f := by
    simp only [List.mem_cons] at mem ⊢
    tauto
  refine next q' heap result ⟨run.toHoldState.next lib (grown.less (fun r mem => ?_)
    (fun r mem => ?_) self le_rfl le_rfl) (pool.cons new run.pool.live |>.less fun r mem => ?_) ?_
      (fun r mem u at_ => ?_) (fun r mem => same (List.mem_append_right _ mem) (far r mem)) bytes
        (lock.same (same (.head _) one)) (same (.tail _ (.head _)) two)
        (fun x hit => third x (part x hit)) ((third.read (by region)).trans free) top thread,
          coins.same run.coins fun r mem => bytes r (BestStore.coins_sub mem)⟩
    (fun r mem x hit off => spares r (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) x
      hit off) frozen
  · exact ⟨r, (swap r mem).elim (fun eq => eq ▸ .head _) (.tail _), .refl⟩
  · refine ⟨r, (List.mem_append.mp mem).elim (fun mem => (swap r mem).elim (fun eq => eq ▸ .head _)
      fun mem => .tail _ (List.mem_append_left _ mem)) fun mem =>
        .tail _ (List.mem_append_right _ mem), .refl⟩
  · refine ⟨r, (List.mem_append.mp mem).elim (fun mem => (swap r mem).elim (fun eq => eq ▸ .head _)
      fun mem => .tail _ (List.mem_append_left _ mem)) fun mem =>
        .tail _ (List.mem_append_right _ mem), .refl⟩
  · refine List.pairwise_cons.mpr ⟨fun r mem => ?_, List.pairwise_cons.mpr ⟨fun r mem => ?_,
      List.pairwise_cons.mpr ⟨fun r mem => ?_, List.pairwise_cons.mpr ⟨fun r mem => ?_, old''.2⟩⟩⟩⟩
    · simp only [List.mem_cons] at mem
      rcases mem with rfl | rfl | rfl | mem
      · exact old.1 _ (.head _)
      · exact old.1 _ (.tail _ (.head _))
      · exact (away (.head _)).symm
      · exact old.1 _ (.tail _ (.tail _ mem))
    · simp only [List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      · exact old'.1 _ (.head _)
      · exact (away (.tail _ (.head _))).symm
      · exact old'.1 _ (.tail _ mem)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact (away (.tail _ (.tail _ (.head _)))).symm
      · exact old''.1 _ mem
    · exact away (.tail _ (.tail _ (.tail _ mem)))
  · rcases swap u at_ with rfl | at_
    · exact (apart r (List.mem_append_right _ mem)).symm
    · exact run.clear r mem u at_

/-- The function goes on behind a call that returns a new object at X10 and writes the ranges
`rs`. -/
abbrev HoldNew (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (rs f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (depth e : Nat) (m : Memory) (at_ : Word) (size : Nat)
    (out : (Nat → Word) → Memory → Prop) (post : State → Prop) : Prop :=
  ∀ q heap, out q heap →
    HoldRun G V C S H ((q 10, size) :: f) ((q 10, size) :: n) s t l W c depth e q heap →
    Spares f rs m heap → Frozen G.p m heap →
    Leads G.p G.lib ⟨at_, q, heap⟩ post

/-- The call writes parts of other ranges. -/
private theorem HoldNew.narrow {vs : List (Word × Nat)} {m : Memory}
    (next : HoldNew G V C S H vs f n s t l W c depth e m at_ size out post)
    (sub : Covered rs vs) : HoldNew G V C S H rs f n s t l W c depth e m at_ size out post :=
  fun q heap result run spares frozen => next q heap result run (fun r mem x hit off =>
    spares r mem x hit (outside_iff.mpr fun u one other => by
      obtain ⟨w, at_, part⟩ := sub u one
      exact outside_iff.mp off w at_ (part x other))) frozen

/-- A call returns a new object. It writes ranges of the function. -/
theorem HoldRun.grow (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ rs k fun q' heap =>
      Fresh G m heap [] (q' 10, size) ∧ out q' heap))
    (wide : Covered rs f) (cheap : k ≤ e)
    (next : HoldNew G V C S H rs f n s t l W c depth (e - k) m (q 1) size out post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post :=
  run.growSized (size := fun _ => size) lib coins call wide cheap next

/-- `newobject` returns a zeroed object. The type gives its size. -/
theorem HoldRun.objectNear (run : HoldRun G V C S H f n s t l W c depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (args : Covered [(H.sp + 8#64, 8)] f)
    (deep : G.deep + 512 ≤ depth) (size al : Nat) (type : Within S.I (q 10, 48))
    (bytes : readLE S.start (q 10) 8 = BitVec.ofNat 64 size) (small : size ≤ 4096)
    (even : size % al = 0) (even' : 8 % al = 0) (link : (q 1).toNat % 2 = 0) (cheap : G.fee ≤ e)
    (next : HoldNew G V C S H [(H.sp + 8#64, 8)] f n s t l W c depth (e - G.fee) m (q 1) size
      (fun q' heap => Owned G.p.readable G.p.writable al (q' 10, size) ∧ Zeros heap (q' 10) size)
        post) : Leads G.p G.lib ⟨0x29f40#64, q, m⟩ post := by
  have top := run.top
  exact run.grow lib coins (rt.newObject S q m size al (run.toHoldState.start (qs := [])
    (ks := []) link args (by rw [top]; region) (fun _ mem => nomatch mem)
    (fun _ mem => nomatch mem) (by omega) cheap ⟨fun _ mem => (nomatch mem), trivial⟩) type bytes
    small even even') (by rw [top]; exact args) cheap (by rw [top]; exact next)

/-- `newobject` returns a zeroed object. The space for arguments may change. -/
theorem HoldRun.object (run : HoldRun G V C S H f n s t l W c depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (args : Covered [holdArgs H.sp] f)
    (deep : G.deep + 512 ≤ depth) (size al : Nat) (type : Within S.I (q 10, 48))
    (bytes : readLE S.start (q 10) 8 = BitVec.ofNat 64 size) (small : size ≤ 4096)
    (even : size % al = 0) (even' : 8 % al = 0) (link : (q 1).toNat % 2 = 0) (cheap : G.fee ≤ e)
    (next : HoldNew G V C S H [holdArgs H.sp] f n s t l W c depth (e - G.fee) m (q 1) size
      (fun q' heap => Owned G.p.readable G.p.writable al (q' 10, size) ∧ Zeros heap (q' 10) size)
        post) : Leads G.p G.lib ⟨0x29f40#64, q, m⟩ post := by
  have near : Covered [(H.sp + 8#64, 8)] f := List.forall_mem_singleton.mpr (by
    obtain ⟨w, at_, part⟩ := args _ (.head _)
    exact ⟨w, at_, Part.trans (by region) part⟩)
  exact run.objectNear rt lib coins near deep size al type bytes small even even' link cheap
    (next.narrow (by region))

/-- `makeslice` returns zeroed elements. -/
theorem HoldRun.slice (run : HoldRun G V C S H f n s t l W c depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (args : Covered [holdArgs H.sp] f)
    (deep : G.deep + 512 ≤ depth) (size cap : Nat) (type : Within S.I (q 10, 48))
    (bytes : readLE S.start (q 10) 8 = BitVec.ofNat 64 size) (a₁ : q 11 = 0#64)
    (a₂ : q 12 = BitVec.ofNat 64 cap) (small : size < 2 ^ 32) (few : cap < 2 ^ 32)
    (fits : size * cap ≤ 2 ^ 32) (even : size % 8 = 0) (link : (q 1).toNat % 2 = 0)
    (cheap : G.fee + 2 * (size * cap) ≤ e)
    (next : HoldNew G V C S H [holdArgs H.sp] f n s t l W c depth (e - (G.fee + 2 * (size * cap)))
      m (q 1)
      (size * cap) (fun q' heap => Owned G.p.readable G.p.writable 8 (q' 10, size * cap) ∧
        Zeros heap (q' 10) (size * cap)) post) : Leads G.p G.lib ⟨0x7e360#64, q, m⟩ post := by
  have top := run.top
  have sub : Covered [(q 2 + 8#64, 24)] [holdArgs H.sp] := by rw [top]; region
  have wide : Covered [(q 2 + 8#64, 24)] f := List.forall_mem_singleton.mpr (by
    obtain ⟨u, one, part⟩ := sub _ (.head _)
    obtain ⟨w, two, part'⟩ := args u one
    exact ⟨w, two, part.trans part'⟩)
  exact run.grow lib coins (rt.makeSlice S q m size 0 cap 8 (run.toHoldState.start (qs := [])
    (ks := []) link args (by rw [top]; region) (fun _ mem => nomatch mem)
    (fun _ mem => nomatch mem) (by omega) cheap ⟨fun _ mem => (nomatch mem), trivial⟩) type bytes a₁
    a₂ small (Nat.zero_le _) few fits even rfl) wide cheap (next.narrow sub)

end BtcLean.Impl.ISA.RV64.Chain
