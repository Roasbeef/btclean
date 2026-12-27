import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # What a Go function expects at its entry on x86-64

  The machine code of a callee stores its arguments in the spill area of its
  caller. It could destroy an operand that overlaps this area. So the ranges
  that a function writes must meet no other range of the call.

  Checked claims:
  * `Ready.linked`: calls and writes to the ranges leave the return address
    alone.
  * `Ready.enter`: a function that is ready has a frame of its own. The frame
    meets none of its other ranges.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given World Stack Able Held Now frame_nat)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A function can start with the registers `r`. It may write the ranges
`rs`. It may rely on `rs` and `l` across its own calls. It needs `depth`
bytes of stack below the return address and takes at most `cost` from the
heap. -/
structure Ready (G : Program) (S : Given) (r : Nat → Word) (m : Memory)
    (rs l : List (Word × Nat)) (depth cost : Nat) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- It is on the stack. -/
  high : (r 4).toNat + 8 ≤ G.top
  /-- No range to write has the return address. -/
  clear : Away (r 4, 8) rs
  /-- The direction flag is clear. -/
  forward : Forward r
  /-- XMM15 is zero. -/
  zero : r 46 = 0#64 ∧ r 47 = 0#64
  /-- R14 has the goroutine. -/
  thread : r 14 = G.thread
  /-- The runtime can serve calls. -/
  world : World G.base S m
  /-- There is enough stack. -/
  stack : Stack G.base S (r 4) depth
  /-- The function may write its ranges. -/
  able : ∀ r ∈ rs, Able G.base S r
  /-- The caller leaves alone the ranges to write. -/
  held : ∀ s ∈ rs, Held G.base (r 4) m s
  /-- The caller leaves alone the ranges to read. -/
  shown : ∀ s ∈ l, Held G.base (r 4) m s
  /-- No range to write meets another range. -/
  separate : RV64.Go.Separate rs l
  /-- The heap has room. -/
  room : cost ≤ G.heap.room m

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {rs l : List (Word × Nat)}
  {depth d n cost : Nat} {sp : Word}

/-- The bytes of the return address. -/
private theorem link_hits (high : (r 4).toNat + 8 ≤ G.top) {x : Word} (hit : Hits (r 4, 8) x) :
    (r 4).toNat ≤ x.toNat ∧ x.toNat < G.top := by
  have hit : (x - r 4).toNat < 8 := hit
  have := G.top_le
  have := x.isLt
  rw [BitVec.toNat_sub] at hit
  omega

/-- Calls leave the return address alone. -/
theorem Ready.linked (h : Ready G S r m rs l depth cost) : Held G.base (r 4) m (r 4, 8) := by
  intro x hit
  obtain ⟨low, high⟩ := link_hits h.high hit
  have below : G.heap.floor + depth ≤ (r 4).toNat := h.stack.low
  have inner := (Nat.le_add_right _ _).trans (below.trans low)
  refine ⟨h.world.stack x inner high, fun mine => ?_, .inr low⟩
  have := G.records_off x mine
  omega

/-- The return address can be read. -/
theorem Ready.top (h : Ready G S r m rs l depth cost) : Shown (reads G.p) 8 (r 4, 8) := by
  have low : G.heap.floor + depth ≤ (r 4).toNat := h.stack.low
  refine ⟨h.stack.aligned, by have := h.high; have := G.top_le; dsimp only; omega, fun i lt => ?_⟩
  have use := link_hits h.high (hits_offset (a := r 4) lt)
  exact (G.base.stack _ ((Nat.le_add_right _ _).trans (low.trans use.1)) use.2).1

/-- The same state in the form of the module for the heap and the stack. All
ranges count as ranges to read. -/
private theorem Ready.plain (h : Ready G S r m rs l depth cost) :
    RV64.Go.Ready G.base S (fun j => if j = 2 then r 4 else if j = 27 then r 14 else 0) m []
      (rs ++ (r 4, 8) :: l) depth cost where
  link := rfl
  thread := h.thread
  world := h.world
  stack := h.stack
  able := fun _ mem => (nomatch mem)
  held := fun _ mem => (nomatch mem)
  shown := fun s mem => (List.mem_append.mp mem).elim (h.held s) fun mem =>
    List.forall_mem_cons.mpr ⟨h.linked, h.shown⟩ s mem
  separate := trivial
  room := h.room

/-- A frame meets no range that calls leave alone. -/
theorem Ready.frame (h : Ready G S r m rs l depth cost) (fit : n ≤ depth) :
    Away (r 4 - BitVec.ofNat 64 n, n) (rs ++ (r 4, 8) :: l) := h.plain.frame fit

/-- The state behind the allocation of a frame. The frame has `n` bytes with
the return address of the next callee. -/
theorem Ready.enter (h : Ready G S r m rs l depth cost) (split : d + n ≤ depth)
    (even : n % 8 = 0) (at_ : sp = r 4 - BitVec.ofNat 64 n) :
    Now G.base S ⟨r 4, rs, cost, m⟩ sp d ((sp, n) :: rs) ((sp, n) :: (rs ++ (r 4, 8) :: l)) []
      cost m :=
  have now := h.plain.enter split even at_
  { now with
    able := List.forall_mem_cons.mpr ⟨now.able _ (.head _), h.able⟩
    mine := List.forall_mem_cons.mpr ⟨fun x hit safe _ =>
      now.mine _ (.head _) x hit safe (outside_iff.mpr fun _ mem => (nomatch mem)),
      fun s mem _ hit _ off => outside_iff.mp off s mem hit⟩
    kept := fun _ _ _ => rfl }

/-- The return address of the next callee is on the stack. -/
theorem Ready.below (h : Ready G S r m rs l depth cost) (fit : n ≤ depth) (some_ : 8 ≤ n) :
    (r 4 - BitVec.ofNat 64 n).toNat + 8 ≤ G.top := by
  have := h.high
  have : G.heap.floor + depth ≤ (r 4).toNat := h.stack.low
  rw [frame_nat (by omega)]
  omega

/-- The frame can be read and written. -/
theorem Ready.owned (h : Ready G S r m rs l depth cost) (fit : n ≤ depth) (even : n % 8 = 0) :
    Owned (reads G.p) (writes G.p) 8 (r 4 - BitVec.ofNat 64 n, n) := h.stack.owned fit even

/-- The bound of the stack can be read. -/
theorem Ready.guard (h : Ready G S r m rs l depth cost) :
    Shown (reads G.p) 8 (G.thread + 16#64, 8) := h.world.guard

/-- The bound of the stack is an input. -/
theorem Ready.guard_in (h : Ready G S r m rs l depth cost) :
    Within S.I (G.thread + 16#64, 8) := h.world.guard_in

/-- The bound lies below the stack pointer. -/
theorem Ready.bound (h : Ready G S r m rs l depth cost) (lt : 0 < depth) :
    (readLE S.start (G.thread + 16#64) 8).toNat < (r 4).toNat := h.stack.bound_lt lt

/-- The bound lies `n` bytes below the stack pointer. A function with a large
frame checks this. -/
theorem Ready.bound_below (h : Ready G S r m rs l depth cost) {e : Nat}
    (at_ : Nat.beq ((e + n) % 2 ^ 64) 0 = true) (lt : n < depth) :
    (readLE S.start (G.thread + 16#64) 8).toNat < (r 4 + BitVec.ofNat 64 e).toNat :=
  h.stack.bound_below at_ lt

end BtcLean.Impl.ISA.X86.Go
