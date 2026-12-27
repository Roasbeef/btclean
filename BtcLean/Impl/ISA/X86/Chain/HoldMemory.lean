import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.HoldCall

/-!
  # New objects during a reorganization on x86-64

  Checked claims:
  * `HoldCall.grow`: a call returns a new object. The function owns it.
  * `HoldCall.objectNear`: `newobject` returns a zeroed object. It writes eight bytes of the
    space for arguments.
  * `HoldCall.object`: the same, but the whole space for arguments may change.
  * `HoldCall.slice`: `makeslice` returns zeroed elements.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Fresh Given IndexView Now)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n rs : List (Word × Nat)} {s : BestStore} {t pc fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k size : Nat} {q : Nat → Word} {g : Flags}
  {m : Memory} {post : State → Prop} {out : (Nat → Word) → Memory → Prop}

/-- The function goes on behind a call that returns a new object at RAX and writes the ranges
`rs`. -/
abbrev HoldNew (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (rs f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (depth e : Nat) (m : Memory) (fs : Word) (size : Nat)
    (out : (Nat → Word) → Memory → Prop) (post : State → Prop) : Prop :=
  ∀ q g heap, out q heap →
    HoldRun G V C S H ((q 0, size) :: f) ((q 0, size) :: n) s t l W c depth e q heap →
    Spares f rs m heap → Frozen (user G.p) m heap →
    Leads G.p G.lib ⟨readLE m H.sp 8, q, g, heap, fs⟩ post

/-- The call writes parts of other ranges. -/
private theorem HoldNew.narrow {vs : List (Word × Nat)} {m : Memory}
    (next : HoldNew G V C S H vs f n s t l W c depth e m fs size out post)
    (sub : Covered rs vs) : HoldNew G V C S H rs f n s t l W c depth e m fs size out post :=
  fun q g heap result run spares frozen => next q g heap result run (fun r mem x hit off =>
    spares r mem x hit (outside_iff.mpr fun u one other => by
      obtain ⟨w, at_, part⟩ := sub u one
      exact outside_iff.mp off w at_ (part x other))) frozen

/-- A call returns a new object. It writes ranges of the function. -/
theorem HoldCall.grow (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (call : Leads G.p G.lib ⟨pc, q, g, m, fs⟩ (Returned G ⟨pc, q, g, m, fs⟩ rs k fun q' heap =>
      Fresh G.base m heap [] (q' 0, size) ∧ out q' heap))
    (wide : Covered rs f) (cheap : k ≤ e)
    (next : HoldNew G V C S H rs f n s t l W c depth (e - k) m fs size out post) :
    Leads G.p G.lib ⟨pc, q, g, m, fs⟩ post := by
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
  refine leads_keep run.now run.pool call .refl run.regs.top wide' (left wide') (left self)
    cheap fun q' g' heap top same' forward was now _ spares ⟨pool, bytes, new, result⟩ frozen => ?_
  rw [run.regs.top]
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) (away : Away r rs) :
      Same r m heap := fun x hit => spares r mem x hit
    (outside_iff.mpr fun u one other => away u one x hit other)
  have grown := Now.grow (r := (q' 0, size)) was now new fun _ mem => nomatch mem
  have apart : Away (q' 0, size) (holdRanges H.i H.v f ++ H.kept) :=
    was.away new self fun _ mem => nomatch mem
  have third : Same (H.v, 32) m heap :=
    same (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) three
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  have away {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f) : Apart (q' 0, size) r :=
    apart r (List.mem_append_left _ mem)
  have old := List.pairwise_cons.mp run.apart
  have old' := List.pairwise_cons.mp old.2
  have old'' := List.pairwise_cons.mp old'.2
  have swap (r : Word × Nat) (mem : r ∈ holdRanges H.i H.v ((q' 0, size) :: f)) :
      r = (q' 0, size) ∨ r ∈ holdRanges H.i H.v f := by
    simp only [List.mem_cons] at mem ⊢
    tauto
  have whole (r : Word × Nat) (mem : r ∈ holdRanges H.i H.v ((q' 0, size) :: f) ++ H.kept) :
      ∃ u ∈ (q' 0, size) :: (holdRanges H.i H.v f ++ H.kept), Part r u :=
    ⟨r, (List.mem_append.mp mem).elim (fun mem => (swap r mem).elim (fun eq => eq ▸ .head _)
      fun mem => .tail _ (List.mem_append_left _ mem)) fun mem =>
        .tail _ (List.mem_append_right _ mem), .refl⟩
  refine next q' g' heap result (run.back (HoldCore.next (f' := (q' 0, size) :: f) run.toHoldRun lib
    coins (grown.less (fun r mem => ⟨r, (swap r mem).elim (fun eq => eq ▸ .head _) (.tail _),
        .refl⟩) whole self
      le_rfl le_rfl) (pool.cons new run.pool.live |>.less whole) ?_ (fun r mem u at_ => ?_)
        (fun r mem => same (List.mem_append_right _ mem) (far r mem)) bytes
        (lock.same (same (.head _) one)) (same (.tail _ (.head _)) two)
        (fun x hit => third x (part x hit)) ((third.read (by region)).trans free)) top same'
            forward)
    (fun r mem x hit off => spares r (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) x
      hit off) frozen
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

/-- `newobject` returns a zeroed object. The type gives its size. -/
theorem HoldCall.objectNear (run : HoldCall G V C S H f n s t l W c depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (args : Covered [(H.sp + 8#64, 8)] f)
    (deep : G.deep + 512 ≤ depth) (size al : Nat) (type : Within S.I (q 0, 48))
    (bytes : readLE S.start (q 0) 8 = BitVec.ofNat 64 size) (small : size ≤ 4096)
    (even : size % al = 0) (even' : 8 % al = 0) (cheap : G.fee ≤ e)
    (next : HoldNew G V C S H [(H.sp + 8#64, 8)] f n s t l W c depth (e - G.fee) m fs size
      (fun q' heap => Owned (reads G.p) (writes G.p) al (q' 0, size) ∧ Zeros heap (q' 0) size)
        post) : Leads G.p G.lib ⟨0x421c20#64, q, g, m, fs⟩ post := by
  have top := run.regs.top
  exact run.grow lib coins (rt.newObject S q g m fs size al (run.start (qs := [])
    (ks := []) args (by rw [top]; region) (fun _ mem => nomatch mem)
    (fun _ mem => nomatch mem) (by rw [top]; region) (by omega) cheap
      ⟨fun _ mem => (nomatch mem), trivial⟩) type bytes small even even') (by rw [top]; exact args)
        cheap (by rw [top]; exact next)

/-- `newobject` returns a zeroed object. The space for arguments may change. -/
theorem HoldCall.object (run : HoldCall G V C S H f n s t l W c depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (args : Covered [holdArgs H.sp] f)
    (deep : G.deep + 512 ≤ depth) (size al : Nat) (type : Within S.I (q 0, 48))
    (bytes : readLE S.start (q 0) 8 = BitVec.ofNat 64 size) (small : size ≤ 4096)
    (even : size % al = 0) (even' : 8 % al = 0) (cheap : G.fee ≤ e)
    (next : HoldNew G V C S H [holdArgs H.sp] f n s t l W c depth (e - G.fee) m fs size
      (fun q' heap => Owned (reads G.p) (writes G.p) al (q' 0, size) ∧ Zeros heap (q' 0) size)
        post) : Leads G.p G.lib ⟨0x421c20#64, q, g, m, fs⟩ post := by
  have near : Covered [(H.sp + 8#64, 8)] f := List.forall_mem_singleton.mpr (by
    obtain ⟨w, at_, part⟩ := args _ (.head _)
    exact ⟨w, at_, Part.trans (by region) part⟩)
  exact run.objectNear rt lib coins near deep size al type bytes small even even' cheap
    (next.narrow (by region))

/-- `makeslice` returns zeroed elements. -/
theorem HoldCall.slice (run : HoldCall G V C S H f n s t l W c depth e q m) (rt : Runtime G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (args : Covered [holdArgs H.sp] f)
    (deep : G.deep + 512 ≤ depth) (size cap : Nat) (type : Within S.I (q 0, 48))
    (bytes : readLE S.start (q 0) 8 = BitVec.ofNat 64 size) (a₁ : q 3 = 0#64)
    (a₂ : q 1 = BitVec.ofNat 64 cap) (small : size < 2 ^ 32) (few : cap < 2 ^ 32)
    (fits : size * cap ≤ 2 ^ 32) (even : size % 8 = 0) (cheap : G.fee + 2 * (size * cap) ≤ e)
    (next : HoldNew G V C S H [holdArgs H.sp] f n s t l W c depth
      (e - (G.fee + 2 * (size * cap))) m fs (size * cap) (fun q' heap =>
        Owned (reads G.p) (writes G.p) 8 (q' 0, size * cap) ∧ Zeros heap (q' 0) (size * cap))
          post) : Leads G.p G.lib ⟨0x48adc0#64, q, g, m, fs⟩ post := by
  have top := run.regs.top
  have sub : Covered [(q 4 + 8#64, 24)] [holdArgs H.sp] := by rw [top]; region
  exact run.grow lib coins (rt.makeSlice S q g m fs size 0 cap 8 (run.start (qs := [])
    (ks := []) args (by rw [top]; region) (fun _ mem => nomatch mem)
    (fun _ mem => nomatch mem) (by rw [top]; region) (by omega) cheap
      ⟨fun _ mem => (nomatch mem), trivial⟩) type bytes a₁ a₂ small (Nat.zero_le _) few fits even
        rfl) (fun r mem => by
          obtain ⟨u, one, part⟩ := sub r mem
          obtain ⟨w, two, part'⟩ := args u one
          exact ⟨w, two, part.trans part'⟩) cheap (next.narrow sub)

end BtcLean.Impl.ISA.X86.Chain
