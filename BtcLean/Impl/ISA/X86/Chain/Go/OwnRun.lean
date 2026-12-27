import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.X86.Chain.Go.Freeze

/-!
  # The rest of a function as a run of its own on x86-64

  A function has made new objects that never change again. For the rest of the
  function they are inputs like all others.

  Checked claims:
  * `own_run`: the rest is a run with more inputs. Its return is a return of the
    whole function.
  * `Ready.again`: the function could have started with the memory of now.
  * `Ready.bare`: a part of a function can forget the ranges of the caller.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Fresh Given Lasting Now Pool)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {sp pc fs : Word} {depth d k c cost : Nat} {f : Flags}
  {w l n N w' l' rs ws hs : List (Word × Nat)} {m m₀ : Memory} {r : Nat → Word}

/-- The rest of the function is a run with the inputs `N`. It owns the ranges `w'`
and `hs`. -/
theorem own_run (now : Now G.base S ⟨r 4, rs, cost, m₀⟩ sp depth w l n k m)
    (pool : Pool G.base S ⟨r 4, rs, cost, m₀⟩ sp l hs m) (last : ∀ s ∈ N, Lasting G.base m s)
    (sub : Covered w' w) (use : Covered l' l) (inner : Covered w' l')
    (far : ∀ s ∈ w', Away s N) (far' : ∀ s ∈ hs, Away s N)
    (link : readLE m (r 4) 8 = readLE m₀ (r 4) 8) :
    Now G.base (S.keep m N) ⟨r 4, w' ++ hs, k, m⟩ sp depth w' l' [] k m ∧
      Pool G.base (S.keep m N) ⟨r 4, w' ++ hs, k, m⟩ sp l' hs m ∧
      (∀ s ∈ w' ++ hs, Fresh G.base m m (w' ++ hs) s) ∧
      ∀ out t, Returned G ⟨pc, r, f, m, fs⟩ (w' ++ hs) k out t →
        Returned G ⟨pc, r, f, m₀, fs⟩ rs cost out t := by
  have both := now.with_pool pool
  have wide {u v : List (Word × Nat)} (h : Covered u v) : Covered (u ++ hs) (v ++ hs) :=
    fun s mem => by
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨q, one, part⟩ := h s mem
        exact ⟨q, List.mem_append_left _ one, part⟩
      · exact ⟨s, List.mem_append_right _ mem, .refl⟩
  have own := both.keep last (wide sub) (wide use)
    fun s mem => (List.mem_append.mp mem).elim (far s) (far' s)
  refine ⟨own.drop_pool, own.pool (pool.less use).away, fun s mem x hit => ?_, fun out t back =>
    { back with
      at_ := back.at_.trans link
      live := fun x use => back.live x (both.live x use)
      room := ?_
      kept := fun x safe off => ?_ }⟩
  · obtain ⟨one, two, _⟩ := own.able s mem x hit
    obtain ⟨q, at_, part⟩ := wide inner s mem
    exact ⟨one, two, (own.held q at_ x (part x hit)).live, fun _ => ⟨s, mem, hit⟩⟩
  · have one : G.heap.room m₀ + k ≤ G.heap.room m + cost := both.room
    have two : G.heap.room m ≤ G.heap.room t.mem + k := back.room
    dsimp only
    omega
  · refine (back.kept x ⟨both.live x safe.live, safe.user, safe.high⟩
      (outside_iff.mpr fun s mem hit => ?_)).trans (both.kept x safe off)
    obtain ⟨q, one, part⟩ := wide sub s mem
    exact both.mine q one x (part x hit) safe off

/-- The function could have started with the memory of now. -/
theorem Ready.again {q : List (Word × Nat)} (h : Ready G S r m₀ rs q depth cost)
    (now : Now G.base S ⟨r 4, ws, c, m₀⟩ sp d w l n k m)
    (link : readLE m (r 4) 8 = readLE m₀ (r 4) 8) (last : ∀ s ∈ N, Lasting G.base m s)
    (far : ∀ s ∈ rs, Away s N) : Ready G (S.keep m N) r m rs q depth k where
  link := by rw [link]; exact h.link
  high := h.high
  clear := h.clear
  forward := h.forward
  zero := h.zero
  thread := h.thread
  world := now.world.keep last
  stack := h.stack.keep now.world
  able s mem := (h.able s mem).keep (far s mem)
  held s mem := (h.held s mem).grown now.live
  shown s mem := (h.shown s mem).grown now.live
  separate := h.separate
  room := by
    have one : G.heap.room m₀ + k ≤ G.heap.room m + c := now.room
    have two : c ≤ G.heap.room m₀ := now.enough
    omega

/-- A part of a function can forget the ranges of the caller. -/
theorem Ready.bare (h : Ready G S r m rs l depth cost) : Ready G S r m [] [] depth cost :=
  { h with
    clear := fun _ mem => nomatch mem
    able := fun _ mem => nomatch mem
    held := fun _ mem => nomatch mem
    shown := fun _ mem => nomatch mem
    separate := trivial }

end BtcLean.Impl.ISA.X86.Go
