import BtcLean.Impl.ISA.RV64.Chain.Go.Ready

/-!
  # Calls between Go functions on RV64

  Checked claims:
  * `Now.ready`: the state in the middle of a function gives the state that a
    callee expects.
  * `leads_go`: a run to the return of a callee composes with the rest of the
    caller. The caller keeps the contents of its ranges.
  * `leads_meet`: the two sides of a branch around a write barrier meet again.
  * `Now.back`: a jump to the return address with the old stack pointer is a
    return.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp pc x : Word} {depth d k cost : Nat}
  {w l n rs qs : List (Word × Nat)} {m m' : Memory} {r q : Nat → Word} {post : State → Prop}
  {out : (Nat → Word) → Memory → Prop}

/-- A callee can start. -/
theorem Now.ready (now : Now G S A sp depth w l n k m) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (sub : Covered rs w) (use : Covered rs l) (show_ : Covered qs l) (deep : d ≤ depth)
    (cheap : cost ≤ k) (separate : Separate rs qs) :
    Ready G S r m' rs qs d cost := by
  subst top
  have h := now.stores stores
  exact {
    link := link
    thread := thread
    world := h.world
    stack := h.stack.less deep
    able := fun s mem => by obtain ⟨q, one, part⟩ := sub s mem; exact (h.able q one).part part
    held := fun s mem => by obtain ⟨q, one, part⟩ := use s mem; exact (h.held q one).part part
    shown := fun s mem => by obtain ⟨q, one, part⟩ := show_ s mem; exact (h.held q one).part part
    separate := separate
    room := by have := h.room; have := h.enough; omega }

/-- A call and the rest of the caller. -/
theorem leads_go (now : Now G S A sp depth w l n k m)
    (call : Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ rs cost out))
    (stores : Changes w m m') (top : r 2 = sp) (thread : r 27 = G.thread)
    (sub : Covered rs w) (cheap : cost ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l n k m' →
      Now G S A sp depth w l n (k - cost) heap → Still S.I S.start heap → Spares l rs m' heap →
      out q heap → Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  refine (call.frozen G.keep).bind fun t both => ?_
  obtain ⟨⟨at_, same, same', live, room, tidy, kept, result⟩, frozen⟩ := both
  obtain ⟨_, q, heap⟩ := t
  subst at_ top
  have was := now.stores stores
  have able s (mem : s ∈ rs) : Able G S s := by
    obtain ⟨q, one, part⟩ := sub s mem
    exact (now.able q one).part part
  have still : Still S.I S.start heap := fun x own =>
    (kept x ⟨was.world.live x own, was.world.plain x own, (was.world.off x own).imp_right
      was.stack.high.trans⟩ (outside_iff.mpr fun s mem hit => (able s mem x hit).2.2 own)).trans
        (was.world.still x own)
  refine next q heap same (same'.trans thread) was ?_ still
    (fun s mem x hit off => kept x (was.held s mem x hit) off) result frozen
  exact {
    world := { was.world with
      still := still
      live := fun x own => live x (was.world.live x own)
      stack := fun x low high => live x (was.world.stack x low high)
      tidy := tidy }
    first := was.first
    stack := was.stack
    under := was.under
    able := was.able
    held := fun s mem => (was.held s mem).grown live
    mine := was.mine
    made := fun s mem x hit =>
      have h := was.made s mem x hit
      ⟨h.1, h.2.1, live x h.2.2.1, h.2.2.2⟩
    live := fun x use => live x (was.live x use)
    room := by have := was.room; dsimp only at room; omega
    enough := was.enough
    kept := fun x safe off => by
      refine (kept x ⟨was.live x safe.live, safe.user, safe.high.imp_right was.under.trans⟩
        ?_).trans (was.kept x safe off)
      · refine outside_iff.mpr fun s mem hit => ?_
        obtain ⟨q, one, part⟩ := sub s mem
        exact was.mine q one x (part x hit) safe off }

/-- Remember a fact about the current memory. -/
theorem leads_have {p : Permissions} {lib : Library} (claim : Memory → Prop) (h : claim m)
    (next : claim m → Leads p lib ⟨pc, r, m⟩ post) : Leads p lib ⟨pc, r, m⟩ post := next h

/-- The two sides of a branch meet at the address `at_`. The rest of the run
relies only on some registers and on the ranges that calls leave alone. -/
theorem leads_meet (_now : Now G S A sp depth w l n k m) {at_ : Word}
    {rest : (Nat → Word) → Prop}
    (path : Leads G.p G.lib ⟨pc, r, m'⟩ fun t => t.pc = at_ ∧ rest t.regs ∧
      Now G S A sp depth w l n k t.mem ∧ Spares l [] m' t.mem)
    (next : ∀ q heap, rest q → Now G S A sp depth w l n k heap → Still S.I S.start heap →
      Spares l [] m' heap → Frozen G.p m' heap → Leads G.p G.lib ⟨at_, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  refine (path.frozen G.keep).bind fun t both => ?_
  obtain ⟨⟨at_, keep, now, spares⟩, frozen⟩ := both
  obtain ⟨_, q, heap⟩ := t
  subst at_
  exact next q heap keep now now.world.still spares frozen

/-- The side that has reached this address without a call. -/
theorem Now.met (now : Now G S A sp depth w l n k m) (stores : Changes w m m')
    {rest : (Nat → Word) → Prop} (keep : rest r) (at_ : pc = x) :
    Leads G.p G.lib ⟨pc, r, m'⟩ fun t => t.pc = x ∧ rest t.regs ∧
      Now G S A sp depth w l n k t.mem ∧ Spares l [] m' t.mem :=
  .done ⟨at_, keep, now.stores stores, fun _ _ _ _ _ => rfl⟩

/-- The side that has written to a range that nobody relies on. -/
theorem Now.met_scratch {start : Memory} {s : Word × Nat} (now : Now G S A sp depth w l n k m)
    (spot : Scratch G m s) (spares : Spares l [] start m) (stores : Changes [s] m m')
    {rest : (Nat → Word) → Prop} (keep : rest r) (at_ : pc = x) :
    Leads G.p G.lib ⟨pc, r, m'⟩ fun t => t.pc = x ∧ rest t.regs ∧
      Now G S A sp depth w l n k t.mem ∧ Spares l [] start t.mem := by
  have after := (now.scratch spot).stores (stores.mono fun _ mem => by
    rw [List.mem_singleton.mp mem]; exact List.mem_cons_self)
  refine .done ⟨at_, keep, after.less (fun u mem => ⟨u, List.mem_cons_of_mem _ mem, .refl⟩)
    (fun u mem => ⟨u, mem, .refl⟩) (fun u mem => ⟨u, mem, .refl⟩) le_rfl le_rfl,
    fun u mem x hit off => ?_⟩
  refine (stores x (outside_iff.mpr fun v one other => ?_)).trans (spares u mem x hit off)
  obtain rfl := List.mem_singleton.mp one
  exact now.scratch_away spot u mem x other hit

/-- A return. -/
theorem Now.back {entry : Memory} (now : Now G S ⟨r 2, rs, cost, entry⟩ sp depth w l n k m)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (at_ : x = r 1) (top : q 2 = r 2)
    (thread : q 27 = r 27) (ok : (∀ s ∈ n, Fresh G entry m' [] s) → out q m') :
    Leads G.p G.lib ⟨x &&& 18446744073709551614#64, q, m'⟩
      (Returned G ⟨pc, r, entry⟩ rs cost out) := by
  have h := now.stores stores
  refine .done ⟨?_, top, thread, h.live, ?_, h.world.tidy, h.kept, ok h.made⟩
  · subst at_
    exact Symbolic.even_target _ link
  · have := h.room
    dsimp only at this ⊢
    omega

end BtcLean.Impl.ISA.RV64.Go
