import BtcLean.Impl.ISA.RV64.Chain.Go.Returned

/-!
  # What a Go function expects at its entry

  Checked claims:
  * `Ready.enter`: a function that is ready has a frame of its own. The frame
    meets none of its other ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- A function can start with the registers `r`. It may write the ranges
`rs`. It may rely on `rs` and `l` across its own calls. It needs `depth`
bytes of stack and takes at most `cost` from the heap. -/
structure Ready (G : Program) (S : Given) (r : Nat → Word) (m : Memory)
    (rs l : List (Word × Nat)) (depth cost : Nat) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- Register 27 has the goroutine. -/
  thread : r 27 = G.thread
  /-- The runtime can serve calls. -/
  world : World G S m
  /-- There is enough stack. -/
  stack : Stack G S (r 2) depth
  /-- The function may write its ranges. -/
  able : ∀ r ∈ rs, Able G S r
  /-- The caller leaves alone the ranges to write. -/
  held : ∀ s ∈ rs, Held G (r 2) m s
  /-- The caller leaves alone the ranges to read. -/
  shown : ∀ s ∈ l, Held G (r 2) m s
  /-- The heap has room. -/
  room : cost ≤ G.heap.room m

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {rs l : List (Word × Nat)}
  {depth d n cost : Nat} {sp : Word}

/-- A frame meets no range that calls leave alone. -/
theorem Ready.frame (h : Ready G S r m rs l depth cost) (fit : n ≤ depth) :
    Away (r 2 - BitVec.ofNat 64 n, n) (rs ++ l) := fun s mem x hit other => by
  have low := h.stack.low
  have near := frame_hits (by omega) hit
  have := (((List.mem_append.mp mem).elim (h.held s) (h.shown s)) x other).high
  omega

/-- The state behind the allocation of a frame of `n` bytes. -/
theorem Ready.enter (h : Ready G S r m rs l depth cost) (split : d + n ≤ depth)
    (even : n % 8 = 0) (at_ : sp = r 2 - BitVec.ofNat 64 n) :
    Now G S ⟨r 2, rs, cost, m⟩ sp d ((sp, n) :: rs) ((sp, n) :: (rs ++ l)) [] cost m := by
  subst at_
  have low := h.stack.low
  have high := h.stack.high
  have at_ := frame_nat (sp := r 2) (n := n) (by omega)
  have inner x (hit : Hits (r 2 - BitVec.ofNat 64 n, n) x) := frame_hits (by omega) hit
  exact {
    world := h.world
    first := h.world
    stack := h.stack.below split even
    under := by dsimp only; omega
    able := List.forall_mem_cons.mpr ⟨fun x hit => by
      have := inner x hit
      refine ⟨(G.stack x (by omega) (by omega)).2, fun mine => ?_, fun own => ?_⟩
      · have := G.records_off x mine
        omega
      · have := h.world.off x own
        omega, h.able⟩
    held := List.forall_mem_cons.mpr ⟨fun x hit => by
        have := inner x hit
        refine ⟨h.world.stack x (by omega) (by omega), fun mine => ?_, .inr (by omega)⟩
        have := G.records_off x mine
        omega, fun s mem =>
        ((List.mem_append.mp mem).elim (h.held s) (h.shown s)).deeper (by omega)⟩
    mine := List.forall_mem_cons.mpr ⟨fun x hit safe _ => by
      have := inner x hit
      have := safe.high
      dsimp only at this
      omega, fun s mem x hit _ off => outside_iff.mp off s mem hit⟩
    made := fun _ mem => by cases mem
    live := fun _ => id
    room := le_rfl
    enough := h.room
    kept := fun _ _ _ => rfl }

end BtcLean.Impl.ISA.RV64.Go
