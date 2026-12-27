import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall
import BtcLean.Impl.ISA.RV64.Decode.Gave

/-!
  # Calls that give objects away

  A caller owns objects in a pool of ranges. A callee can give some of them away.
  The other objects stay as they are, and the rest of the caller is a run of its
  own.

  Checked claims:

  * `Now.gives`: the state behind such a call, and what remains to prove.
  * `leads_give`: a call that gives ranges away and the rest of the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {S : Given} {sp pc pc' : Word} {depth k cost c : Nat}
  {w l n rs gs hs ws ws' given given' : List (Word × Nat)} {m₀ m m' : Memory} {r v : Nat → Word}
  {out out' : (Nat → Word) → Memory → Prop}

/-- An address outside two lists of ranges is outside both of them together. -/
theorem outside_both {x : Word} (one : Outside rs x) (two : Outside gs x) :
    Outside (rs ++ gs) x := outside_iff.mpr fun s mem hit =>
  (List.mem_append.mp mem).elim (fun mem => outside_iff.mp one s mem hit)
    fun mem => outside_iff.mp two s mem hit

/-- The state behind a call that gave the ranges `gs` away. The ranges `hs` stay.
The rest of the caller may give away `given'`. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Go.Now.gives {t : State}
    (now : Now G S ⟨r 2, ws, cost, m₀⟩ sp depth w l n k m)
    (pool : Pool G S ⟨r 2, ws, cost, m₀⟩ sp l (gs ++ hs) m) (far : ∀ s ∈ gs, Away s hs)
    (back : Gave G ⟨pc', v, m'⟩ rs gs c out' t) (frozen : Frozen G.p m' t.mem)
    (stores : Changes w m m') (top : v 2 = sp) (thread : v 27 = G.thread)
    (sub : Covered rs w) (use : Covered rs l) (inner : Covered w l) (cheap : c ≤ k)
    (off : ∀ s ∈ gs, Off G s)
    (cover : ∀ x, G.heap.live m₀ x → Outside given x → Outside (gs ++ given') x)
    (wider : ∀ x, Outside ws' x → Outside given x → Outside ws x)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread →
      Now G S ⟨r 2, w ++ hs, k - c, heap⟩ sp depth w l [] (k - c) heap →
      Still S.I S.start heap → Spares l rs m' heap →
      Pool G S ⟨r 2, w ++ hs, k - c, heap⟩ sp l hs heap → (∀ s ∈ hs, Same s m heap) →
      out' q heap → Frozen G.p m' heap →
      Leads G.p G.lib ⟨v 1, q, heap⟩ (Gave G ⟨pc, r, heap⟩ (w ++ hs) given' (k - c) out)) :
    Leads G.p G.lib t (Gave G ⟨pc, r, m₀⟩ ws' given cost out) := by
  have both := now.with_pool pool
  have was := both.stores (stores.mono fun _ => List.mem_append_left _)
  obtain ⟨at_, same, same', live, room, tidy, kept, result⟩ := back
  obtain ⟨_, q, heap⟩ := t
  subst at_ top
  dsimp only at live room tidy kept result frozen same same'
  have free {x : Word} {ts : List (Word × Nat)} (h : ∀ s ∈ ts, ¬Hits s x) : Outside ts x :=
    outside_iff.mpr h
  have in_rs {x : Word} (mine : ∀ s ∈ w, ¬Hits s x) : Outside rs x := free fun s mem hit => by
    obtain ⟨q, one, part⟩ := sub s mem
    exact mine q one (part x hit)
  have off_rs {s : Word × Nat} {x : Word} (away : Away s l) (hit : Hits s x) : Outside rs x :=
    free fun t mem other => by
      obtain ⟨q, one, part⟩ := use t mem
      exact away q one x hit (part x other)
  have off_gs {s : Word × Nat} {x : Word} (mem : s ∈ l) (hit : Hits s x) : Outside gs x :=
    free fun t one other => pool.away t (List.mem_append_left _ one) s mem x other hit
  have off_input {x : Word} (own : S.I x) : Outside gs x := free fun s mem hit =>
    (pool.able s (List.mem_append_left _ mem) x hit).2.2 own
  have still : Still S.I S.start heap := fun x own =>
    (kept x ⟨was.world.live x own, was.world.plain x own, (was.world.off x own).imp_right
      was.stack.high.trans⟩ (in_rs fun s mem hit => (now.able s mem x hit).2.2 own)
        (off_input own)).trans (was.world.still x own)
  have world : World G S heap := { was.world with
    still := still
    live := fun x own => live x (was.world.live x own) (off_input own)
    stack := fun x low high => live x (was.world.stack x low high) (free fun s mem hit => by
      have := off s mem x hit
      omega)
    tidy := tidy }
  have rooms := was.room
  have enough := was.enough
  dsimp only at rooms enough
  have pool' : Pool G S ⟨r 2, w ++ hs, k - c, heap⟩ (v 2) l hs heap := {
    able := fun s mem => pool.able s (List.mem_append_right _ mem)
    held := fun s mem x hit => by
      have h := was.held s (List.mem_append_right _ (List.mem_append_right _ mem)) x hit
      exact ⟨live x h.live (free fun t one other => far t one s mem x other hit), h.user, h.high⟩
    mine := fun s mem x hit _ out =>
      outside_iff.mp out s (List.mem_append_right _ mem) hit
    away := fun s mem => pool.away s (List.mem_append_right _ mem) }
  refine (next q heap same (same'.trans thread) ?_ still (fun s mem x hit out =>
    kept x (was.held s (List.mem_append_left _ mem) x hit) out (off_gs mem hit)) pool'
      (fun s mem x hit => ?_) result frozen).mono fun t h => ?_
  · exact {
      world := world
      first := world
      stack := was.stack
      under := was.under
      able := now.able
      held := fun s mem x hit => by
        have h := was.held s (List.mem_append_left _ mem) x hit
        exact ⟨live x h.live (off_gs mem hit), h.user, h.high⟩
      mine := fun s mem x hit _ out => outside_iff.mp out s (List.mem_append_left _ mem) hit
      made := fun _ mem => nomatch mem
      live := fun _ => id
      room := le_rfl
      enough := by dsimp only; omega
      kept := fun _ _ _ => rfl }
  · refine (kept x (was.held s (List.mem_append_right _ (List.mem_append_right _ mem)) x hit)
      (off_rs (pool.away s (List.mem_append_right _ mem)) hit)
      (free fun t one other => far t one s mem x other hit)).trans ?_
    exact pool.same inner stores s (List.mem_append_right _ mem) x hit
  · have parts {x : Word} (use : G.heap.live m₀ x) (out : Outside given x) :
        Outside gs x ∧ Outside given' x := by
      have h := outside_iff.mp (cover x use out)
      exact ⟨free fun s mem => h s (List.mem_append_left _ mem),
        free fun s mem => h s (List.mem_append_right _ mem)⟩
    exact {
      at_ := h.at_
      top := h.top
      thread := h.thread
      live := fun x use out => h.live x (live x (was.live x use) (parts use out).1)
        (parts use out).2
      room := by
        have := h.room
        dsimp only at this ⊢
        omega
      tidy := h.tidy
      kept := fun x safe out' more => by
        have out := wider x out' more
        have mine : ∀ s ∈ w ++ (gs ++ hs), ¬Hits s x := fun s mem hit =>
          was.mine s mem x hit safe out
        have one := parts safe.live more
        have use := was.live x safe.live
        refine (h.kept x ⟨live x use one.1, safe.user, safe.high⟩ (free fun s mem => ?_)
          one.2).trans ((kept x ⟨use, safe.user, safe.high.imp_right was.under.trans⟩
            (in_rs fun s mem => mine s (List.mem_append_left _ mem)) one.1).trans
              (was.kept x safe out))
        rcases List.mem_append.mp mem with mem | mem
        · exact mine s (List.mem_append_left _ mem)
        · exact mine s (List.mem_append_right _ (List.mem_append_right _ mem))
      out := h.out }

/-- A call that gives the ranges `gs` away, and the rest of the caller. -/
theorem leads_give (now : Now G S ⟨r 2, ws, cost, m₀⟩ sp depth w l n k m)
    (pool : Pool G S ⟨r 2, ws, cost, m₀⟩ sp l (gs ++ hs) m) (far : ∀ s ∈ gs, Away s hs)
    (call : Leads G.p G.lib ⟨pc', v, m'⟩ (Gave G ⟨pc', v, m'⟩ rs gs c out'))
    (stores : Changes w m m') (top : v 2 = sp) (thread : v 27 = G.thread)
    (sub : Covered rs w) (use : Covered rs l) (inner : Covered w l) (cheap : c ≤ k)
    (off : ∀ s ∈ gs, Off G s)
    (cover : ∀ x, G.heap.live m₀ x → Outside given x → Outside (gs ++ given') x)
    (wider : ∀ x, Outside ws' x → Outside given x → Outside ws x)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread →
      Now G S ⟨r 2, w ++ hs, k - c, heap⟩ sp depth w l [] (k - c) heap →
      Still S.I S.start heap → Spares l rs m' heap →
      Pool G S ⟨r 2, w ++ hs, k - c, heap⟩ sp l hs heap → (∀ s ∈ hs, Same s m heap) →
      out' q heap → Frozen G.p m' heap →
      Leads G.p G.lib ⟨v 1, q, heap⟩ (Gave G ⟨pc, r, heap⟩ (w ++ hs) given' (k - c) out)) :
    Leads G.p G.lib ⟨pc', v, m'⟩ (Gave G ⟨pc, r, m₀⟩ ws' given cost out) :=
  (call.frozen G.keep).bind fun _ back => now.gives pool far back.1 back.2 stores top thread sub
    use inner cheap off cover wider next

end BtcLean.Impl.ISA.RV64.Decode
