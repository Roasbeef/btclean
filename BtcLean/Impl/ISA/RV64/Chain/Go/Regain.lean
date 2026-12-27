import BtcLean.Impl.ISA.RV64.Chain.Go.Call

/-!
  # More ranges for a running function

  Checked claims:
  * `Now.regain`: a part of a function used fewer ranges of the caller than the whole
    function may write. The rest of the function may write all of them.
  * `Now.grows`: the function has allocated several objects.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {A : Activation} {sp base : Word} {depth k cost : Nat}
  {ws w l n K : List (Word × Nat)} {m m₀ : Memory}

/-- The function gets back ranges of its caller. -/
theorem Now.regain (h : Now G S ⟨base, ws, cost, m₀⟩ sp depth w l n k m)
    (able : ∀ s ∈ K, Able G S s) (held : ∀ s ∈ K, Held G base m₀ s) :
    Now G S ⟨base, ws ++ K, cost, m₀⟩ sp depth (w ++ K) (l ++ K) n k m :=
  { h with
    able := fun s mem => (List.mem_append.mp mem).elim (h.able s) (able s)
    held := fun s mem => (List.mem_append.mp mem).elim (h.held s) fun one =>
      ((held s one).deeper h.under).grown h.live
    mine := fun s mem x hit safe off => (List.mem_append.mp mem).elim
      (fun one => h.mine s one x hit safe
        (outside_iff.mpr fun q two => outside_iff.mp off q (List.mem_append_left _ two)))
      fun one => outside_iff.mp off s (List.mem_append_right _ one) hit
    kept := fun x safe off => h.kept x safe
      (outside_iff.mpr fun q two => outside_iff.mp off q (List.mem_append_left _ two)) }

/-- These ranges have not changed. -/
theorem Now.unchanged (h : Now G S ⟨base, ws, cost, m₀⟩ sp depth w l n k m) {s : Word × Nat}
    (held : Held G base m₀ s) (away : Away s ws) : Same s m₀ m := fun x hit =>
  h.kept x (held x hit) (outside_iff.mpr fun q mem other => away q mem x hit other)

/-- New objects belong to the function. -/
theorem Now.grows (h : Now G S A sp depth w l n k m) (fresh : ∀ s ∈ K, Fresh G A.mem m [] s) :
    Now G S A sp depth (K ++ w) (K ++ l) (K ++ n) k m := by
  have free {s x} (mem : s ∈ K) (hit : Hits s x) : ¬G.heap.live A.mem x := fun live => by
    obtain ⟨_, bad, _⟩ := (fresh s mem x hit).2.2.2 live
    cases bad
  exact { h with
    able := fun s mem => (List.mem_append.mp mem).elim (fun one x hit =>
      ⟨(fresh s one x hit).1, (fresh s one x hit).2.1, fun input =>
        free one hit (h.first.live x input)⟩) (h.able s)
    held := fun s mem => (List.mem_append.mp mem).elim (fun one x hit =>
      ⟨(fresh s one x hit).2.2.1, (fresh s one x hit).2.1, by
        by_contra! both
        exact free one hit (h.first.stack x (by omega) (by have := h.stack.high; omega))⟩)
      (h.held s)
    mine := fun s mem => (List.mem_append.mp mem).elim
      (fun one x hit safe _ => free one hit safe.live) (h.mine s)
    made := fun s mem => (List.mem_append.mp mem).elim (fresh s) (h.made s) }

end BtcLean.Impl.ISA.RV64.Go
