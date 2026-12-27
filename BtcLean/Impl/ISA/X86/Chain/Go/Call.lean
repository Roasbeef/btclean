import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # Calls between Go functions on x86-64

  Checked claims:
  * `leads_ready`: the state in the middle of a function gives the state that
    a callee expects.
  * `leads_go`: a run to the return of a callee composes with the rest of the
    caller. The caller keeps the contents of its ranges.
  * `leads_meet`: the two sides of a branch around a write barrier meet again.
  * `leads_leave`: a return instruction with the old stack pointer is a return.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Activation Able Held Fresh Scratch Separate)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp pc x fs : Word} {depth d k cost : Nat}
  {w l n rs qs : List (Word × Nat)} {m m' : Memory} {r q : Nat → Word} {f g : Flags}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop}

/-- A callee can start. -/
theorem leads_ready (now : Now G.base S A sp depth w l n k m) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top) (clear : Away (sp, 8) rs)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (sub : Covered rs w) (use : Covered rs l) (show_ : Covered qs l)
    (deep : d ≤ depth) (cheap : cost ≤ k) (separate : Separate rs qs) :
    Ready G S r m' rs qs d cost := by
  subst top
  have h := now.stores stores
  exact {
    link := link
    high := high
    clear := clear
    forward := forward
    zero := ⟨low_zero, high_zero⟩
    thread := thread
    world := h.world
    stack := h.stack.less deep
    able := fun s mem => by obtain ⟨q, one, part⟩ := sub s mem; exact (h.able q one).part part
    held := fun s mem => by obtain ⟨q, one, part⟩ := use s mem; exact (h.held q one).part part
    shown := fun s mem => by obtain ⟨q, one, part⟩ := show_ s mem; exact (h.held q one).part part
    separate := separate
    room := by
      have : G.heap.room A.mem + k ≤ G.heap.room m' + A.cost := h.room
      have : A.cost ≤ G.heap.room A.mem := h.enough
      omega }

/-- The state after the return of a callee. -/
private theorem resume {t : State} (was : Now G.base S A sp depth w l n k m)
    (back : Returned G ⟨pc, r, f, m, fs⟩ rs cost out t) (top : r 4 = sp) (sub : Covered rs w)
    (cheap : cost ≤ k) : Now G.base S A sp depth w l n (k - cost) t.mem := by
  subst top
  have able s (mem : s ∈ rs) : Able G.base S s := by
    obtain ⟨q, one, part⟩ := sub s mem
    exact (was.able q one).part part
  have still : Still S.I S.start t.mem := fun x own =>
    (back.kept x ⟨was.world.live x own, was.world.plain x own, (was.world.off x own).imp_right
      was.stack.high.trans⟩ (outside_iff.mpr fun s mem hit => (able s mem x hit).2.2 own)).trans
        (was.world.still x own)
  exact {
    world := { was.world with
      still := still
      live := fun x own => back.live x (was.world.live x own)
      stack := fun x low high => back.live x (was.world.stack x low high)
      tidy := back.tidy }
    first := was.first
    stack := was.stack
    under := was.under
    able := was.able
    held := fun s mem => (was.held s mem).grown back.live
    mine := was.mine
    made := fun s mem x hit =>
      have h := was.made s mem x hit
      ⟨h.1, h.2.1, back.live x h.2.2.1, h.2.2.2⟩
    live := fun x use => back.live x (was.live x use)
    room := by
      have : G.heap.room A.mem + k ≤ G.heap.room m + A.cost := was.room
      have : G.heap.room m ≤ G.heap.room t.mem + cost := back.room
      change G.heap.room A.mem + (k - cost) ≤ G.heap.room t.mem + A.cost
      omega
    enough := was.enough
    kept := fun x safe off => by
      refine (back.kept x ⟨was.live x safe.live, safe.user, safe.high.imp_right was.under.trans⟩
        ?_).trans (was.kept x safe off)
      · refine outside_iff.mpr fun s mem hit => ?_
        obtain ⟨q, one, part⟩ := sub s mem
        exact was.mine q one x (part x hit) safe off }

/-- A call and the rest of the caller. The caller resumes with the return
address popped. -/
theorem leads_go (now : Now G.base S A sp depth w l n k m)
    (call : Leads G.p G.lib ⟨pc, r, f, m', fs⟩ (Returned G ⟨pc, r, f, m', fs⟩ rs cost out))
    (stores : Changes w m m') (top : r 4 = sp) (sub : Covered rs w) (cheap : cost ≤ k)
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l n k m' → Now G.base S A sp depth w l n (k - cost) heap →
      Still S.I S.start heap → Spares l rs m' heap → out q heap → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  refine (call.frozen G.keep).bind fun t both => ?_
  obtain ⟨back, frozen⟩ := both
  have was := now.stores stores
  have after := resume was back top sub cheap
  obtain ⟨at_, pop, same, forward, tls, live, room, tidy, kept, result⟩ := back
  obtain ⟨_, q, g, heap, seg⟩ := t
  change seg = fs at tls
  subst at_ tls top
  exact next q g heap pop same forward was after after.world.still
    (fun s mem x hit off => kept x (was.held s mem x hit) off) result frozen

/-- The two sides of a branch meet at the address `at_`. The rest of the run
relies only on some registers and on the ranges that calls leave alone. One
side may have made a call, so the place of the return address is open. -/
theorem leads_meet (_now : Now G.base S A sp depth w l n k m) {at_ : Word}
    {rest : (Nat → Word) → Prop}
    (path : Leads G.p G.lib ⟨pc, r, f, m', fs⟩ fun t => t.pc = at_ ∧ t.fsBase = fs ∧
      rest t.regs ∧ Now G.base S A sp depth w l n k t.mem ∧ Spares l [(sp, 8)] m' t.mem)
    (next : ∀ q g heap, rest q → Now G.base S A sp depth w l n k heap →
      Still S.I S.start heap → Spares l [(sp, 8)] m' heap → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨at_, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  refine (path.frozen G.keep).bind fun t both => ?_
  obtain ⟨⟨at_, tls, keep, now, spares⟩, frozen⟩ := both
  obtain ⟨_, q, g, heap, seg⟩ := t
  change seg = fs at tls
  subst at_ tls
  exact next q g heap keep now now.world.still spares frozen

/-- The side that has reached this address without a call. -/
theorem leads_met (now : Now G.base S A sp depth w l n k m) (stores : Changes w m m')
    {rest : (Nat → Word) → Prop} (keep : rest r) (at_ : pc = x) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ fun t => t.pc = x ∧ t.fsBase = fs ∧ rest t.regs ∧
      Now G.base S A sp depth w l n k t.mem ∧ Spares l [(sp, 8)] m' t.mem :=
  .done ⟨at_, rfl, keep, now.stores stores, fun _ _ _ _ _ => rfl⟩

/-- The side that has made a call and has written to a range that nobody
relies on. -/
theorem leads_met_scratch {start pushed : Memory} {s : Word × Nat}
    (now : Now G.base S A sp depth w l n k m) (spot : Scratch G.base m s)
    (spares : Spares l [] pushed m) (push : Changes [(sp, 8)] start pushed)
    (stores : Changes [s] m m')
    {rest : (Nat → Word) → Prop} (keep : rest r) (at_ : pc = x) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ fun t => t.pc = x ∧ t.fsBase = fs ∧ rest t.regs ∧
      Now G.base S A sp depth w l n k t.mem ∧ Spares l [(sp, 8)] start t.mem := by
  have after := (now.scratch spot).stores (stores.mono fun _ mem => by
    rw [List.mem_singleton.mp mem]; exact List.mem_cons_self)
  refine .done ⟨at_, rfl, keep,
    after.less (fun u mem => ⟨u, List.mem_cons_of_mem _ mem, .refl⟩)
      (fun u mem => ⟨u, mem, .refl⟩) (fun u mem => ⟨u, mem, .refl⟩) le_rfl le_rfl,
    fun u mem x hit off => ?_⟩
  refine (stores x (outside_iff.mpr fun v one other => ?_)).trans
    ((spares u mem x hit (outside_iff.mpr fun _ no => by cases no)).trans (push x off))
  obtain rfl := List.mem_singleton.mp one
  exact now.scratch_away spot u mem x other hit

/-- A return. -/
theorem leads_leave {entry : Memory} (now : Now G.base S ⟨r 4, rs, cost, entry⟩ sp depth w l n k m)
    (stores : Changes w m m') (at_ : x = readLE entry (r 4) 8) (top : q 4 = r 4 + 8#64)
    (same : Keeps savedGo q r) (forward : Forward q)
    (ok : (∀ s ∈ n, Fresh G.base entry m' [] s) → out q m') :
    Leads G.p G.lib ⟨x, q, g, m', fs⟩ (Returned G ⟨pc, r, f, entry, fs⟩ rs cost out) := by
  have h := now.stores stores
  refine .done ⟨at_, top, same, forward, rfl, h.live, ?_, h.world.tidy, h.kept, ok h.made⟩
  have : G.heap.room entry + k ≤ G.heap.room m' + cost := h.room
  dsimp only
  omega

end BtcLean.Impl.ISA.X86.Go
