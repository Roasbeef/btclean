import BtcLean.Impl.ISA.RV64.Decode.ArenaStep
import BtcLean.Impl.ISA.RV64.Decode.Aside

/-!
  # The ranges of the script buffer after a step

  A function that gets bytes from the script buffer must not write the buffer with
  its next stores. The free part and the array of the buffer may belong to a new
  chunk. These ranges become a pool.

  Checked claims:

  * `Now.fresh_pool`: a range of a callee is a pool for the next calls.
  * `Pool.over`: a pool only depends on its addresses.
  * `ArenaStep.hold`: the ranges of the script buffer are a pool after a step.
  * `ArenaStep.carry`: stores to other ranges keep the step.
  * `ArenaStep.finish`: the step of a callee is the step of the whole function.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S : Given} {A : Activation} {sp : Word}
  {depth k k' : Nat} {w l l' w' hs ks new new' old : List (Word × Nat)}
  {m₀ m heap heap' : Memory} {r : Word × Nat} {a p : Word} {s t : Arena} {n cost cost' : Nat}

/-- A range that a callee made or reused is a pool for the next calls. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Go.Now.fresh_pool (was : Now G S A sp depth w l new k m)
    (now : Now G S A sp depth w' l' new' k' heap) (fresh : Fresh G m heap old r)
    (own : Covered old w) (use : Covered old l) (sub : Covered ks l)
    (away : ∀ o ∈ old, Away o ks) : Pool G S A sp ks [r] heap := by
  have one (l : List (Word × Nat)) : Covered [r] (r :: l) := fun q mem =>
    ⟨r, .head _, by rw [List.mem_singleton.mp mem]; exact fun _ => id⟩
  refine (was.join now fresh own use).aside (one _) (one _) fun q mem => ?_
  rw [List.mem_singleton.mp mem]
  exact was.away fresh sub away

/-- A pool only depends on its addresses. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Go.Pool.over (h : Pool G S A sp l hs m)
    (all : ∀ q ∈ ks, ∀ x, Hits q x → ∃ r ∈ hs, Hits r x) : Pool G S A sp l ks m where
  able q mem x hit := by obtain ⟨r, at_, one⟩ := all q mem x hit; exact h.able r at_ x one
  held q mem x hit := by obtain ⟨r, at_, one⟩ := all q mem x hit; exact h.held r at_ x one
  mine q mem x hit := by obtain ⟨r, at_, one⟩ := all q mem x hit; exact h.mine r at_ x one
  away q mem u one x hit := by
    obtain ⟨r, at_, two⟩ := all q mem x hit
    exact h.away r at_ u one x two

/-- The parts of the script buffer after a step from `s` to `t` that gave `n` bytes
at `p`: the array, the free part, the bytes and the header of a new chunk. -/
def stepRanges (s t : Arena) (p : Word) (n : Nat) : List (Word × Nat) :=
  (t.array, 8 * t.room) :: t.free :: (p, n) ::
    (t.chunks.drop s.chunks.length).map fun c => (c.box, 24)

/-- The parts of the script buffer are a pool after a step of a callee. -/
theorem ArenaStep.hold (h : ArenaStep G m heap a s t p n cost)
    (fresh : Fresh G m heap [s.free] (p, n)) (was : Now G S A sp depth w l new k m)
    (now : Now G S A sp depth w' l' new' k' heap)
    (own : Covered [(s.array, 8 * s.room), s.free] w)
    (use : Covered [(s.array, 8 * s.room), s.free] l)
    (own' : Covered [(s.array, 8 * s.room), s.free] w')
    (use' : Covered [(s.array, 8 * s.room), s.free] l') (sub : Covered ks l)
    (one : Away (s.array, 8 * s.room) ks) (two : Away s.free ks) :
    Pool G S A sp ks (stepRanges s t p n) heap := by
  have size := h.at_.size_le
  have inside := h.at_.inside
  have head {l : List (Word × Nat)} (all : Covered [(s.array, 8 * s.room), s.free] l) :
      Covered [(s.array, 8 * s.room)] l := fun q mem => all q (by simp_all)
  have tail {l : List (Word × Nat)} (all : Covered [(s.array, 8 * s.room), s.free] l) :
      Covered [s.free] l := fun q mem => all q (by simp_all)
  have bytes := was.fresh_pool now fresh (tail own) (tail use) sub (by simpa using two)
  unfold arenaLimit at size
  rcases h.place with ⟨rfl, place⟩ |
    ⟨c, i, new, more, start, len, off, at_, array, three, four⟩
  · have old := now.aside own' use' (l' := ks) (by simpa using ⟨one, two⟩)
    refine (old.join bytes).over ?_
    unfold stepRanges
    rw [List.drop_length, List.map_nil]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨fun x hit => ⟨_, .head _, hit⟩, fun x hit => ⟨s.free, by simp, ?_⟩,
      fun x hit => ⟨_, by simp, hit⟩⟩
    dsimp only at size inside
    unfold Hits Arena.free at *
    dsimp only at *
    bv_omega
  · have nil {l : List (Word × Nat)} : Covered [] l := by simp [Covered]
    have box := was.fresh_pool now new.box nil nil sub (by simp)
    have data := was.fresh_pool now new.data nil nil sub (by simp)
    have slots := was.fresh_pool now array (head own) (head use) sub (by simpa using one)
    refine ((slots.join bytes).join (box.join data)).over ?_
    unfold stepRanges
    rw [more, List.drop_left]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      List.map_cons, List.map_nil]
    refine ⟨fun x hit => ⟨_, by simp, hit⟩, fun x hit => ⟨(c.data, c.size), by simp, ?_⟩,
      fun x hit => ⟨_, by simp, hit⟩, fun x hit => ⟨_, by simp, hit⟩⟩
    rw [len, off] at inside
    rw [len] at size
    unfold Hits Arena.free at *
    rw [start, len, off] at hit
    dsimp only at *
    bv_omega

/-- Stores to other ranges keep the step. -/
theorem ArenaStep.carry (h : ArenaStep G m heap a s t p n cost)
    (first : ∀ x, G.heap.live m₀ x → G.heap.live m x)
    (pool : Pool G S A sp ks (stepRanges s t p n) heap') (self : Same (a, 72) heap heap')
    (same : ∀ q ∈ stepRanges s t p n, Same q heap heap')
    (room : G.heap.room m₀ + climb G t.size ≤ G.heap.room heap' + climb G s.size + cost') :
    ArenaStep G m₀ heap' a s t p n cost' := by
  have box (c : Chunk) (more : t.chunks = s.chunks ++ [c]) : (c.box, 24) ∈ stepRanges s t p n := by
    unfold stepRanges
    rw [more, List.drop_left]
    simp
  refine h.across first (fun c more q mem x hit _ => ?_) self (same _ (.head _))
    (fun c more => same _ (box c more)) room
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact pool.live _ (box c more) x hit
  · rcases h.place with ⟨rfl, _⟩ | ⟨c', i, new, more', start, len, off, rfl, _⟩
    · have := congrArg List.length more
      simp at this
    obtain rfl : c' = c := by simpa using more'.symm.trans more
    by_cases low : (x - c'.data).toNat < n
    · exact pool.live (c'.data, n) (by simp [stepRanges]) x low
    · refine pool.live t.free (by simp [stepRanges]) x ?_
      have size := h.at_.size_le
      have inside := h.at_.inside
      unfold Hits Arena.free arenaLimit at *
      rw [start, len, off]
      rw [len, off] at inside
      rw [len] at size
      dsimp only at *
      bv_omega
  · exact pool.live _ (.head _) x hit

/-- The step of a callee is the step of the function. The function made the last
`stores` behind its last call. -/
theorem ArenaStep.finish {final : Memory} (h : ArenaStep G m heap a s t p n cost)
    (fresh : Fresh G m heap [s.free] (p, n)) (now : Now G S A sp depth w l new k heap')
    (live : ∀ x, G.heap.live A.mem x → G.heap.live m x)
    (pool : Pool G S A sp l (stepRanges s t p n) heap')
    (same : ∀ q ∈ stepRanges s t p n, Same q heap heap') (stores : Changes w heap' final)
    (sub : Covered w l) (self : Same (a, 72) heap final)
    (enough : A.cost + climb G t.size ≤ k + climb G s.size + cost') :
    ArenaStep G A.mem final a s t p n cost' ∧ Fresh G A.mem final [s.free] (p, n) := by
  have pool' := pool.stores now.able stores
  have room := now.room
  have keep := room_same now.able stores
  refine ⟨h.carry live pool' self (fun q mem => ?_) (by omega), fresh_across fresh live ?_⟩
  · exact fun x hit => (pool.same sub stores q mem x hit).trans (same q mem x hit)
  · exact fun x hit _ => pool'.live (p, n) (by simp [stepRanges]) x hit

end BtcLean.Impl.ISA.RV64.Decode
