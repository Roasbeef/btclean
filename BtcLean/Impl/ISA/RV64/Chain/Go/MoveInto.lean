import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # A new value for an object in a pool

  If the garbage collector is marking, compiled Go code calls `wbMove` before it copies a
  value with pointers. Here the object that gets the value is a part of a pool.

  Checked claims:
  * `leads_moveInto`: this call keeps the pool.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k n : Nat}
  {w l new hs : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {s : Word × Nat}
  {post : State → Prop}

/-- The object at X11 is a part of the pool, and the function has the value at X12. -/
theorem leads_moveInto (rt : Runtime G) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l hs m) (mem : s ∈ hs) (part : Part (r 11, n) s)
    (own : Within S.I (r 10, 48)) (size : readLE S.start (r 10) 8 = BitVec.ofNat 64 n)
    (few : n ≤ 4096) (shown : Shown G.p.readable 8 (r 11, n))
    (shown' : Shown G.p.readable 8 (r 12, n)) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (value : Covered [(r 12, n)] l)
    (far : Away (sp + 8#64, 24) [(r 12, n)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2a2a8#64, r, m'⟩ post := by
  subst top
  have left {v : List (Word × Nat)} {u : List (Word × Nat)} (h : Covered v u) :
      Covered v (u ++ hs) := fun s mem => by
    obtain ⟨q, one, part⟩ := h s mem
    exact ⟨q, List.mem_append_left _ one, part⟩
  have ready : Ready G S r m' [(r 2 + 8#64, 24)] [(r 11, n), (r 12, n)] G.deep 0 := by
    refine (now.with_pool pool).ready (stores.mono fun _ => List.mem_append_left _) link rfl
      thread (left sub) (left use) (List.forall_mem_cons.mpr
        ⟨⟨s, List.mem_append_right _ mem, part⟩, left value⟩) deep (Nat.zero_le _)
      ⟨away_cons (fun x one two => ?_) far, trivial⟩
    obtain ⟨u, here, part'⟩ := use _ (.head _)
    exact pool.away s mem u here x (part x two) (part' x one)
  exact leads_keep now pool (rt.barrierMove S r m' n ready own size few shown shown') stores rfl
    thread sub use inner (Nat.zero_le _) fun q heap top thread was after still spares out =>
      next q heap top thread was after still spares ⟨out.1, out.2.1⟩

end BtcLean.Impl.ISA.RV64.Go
