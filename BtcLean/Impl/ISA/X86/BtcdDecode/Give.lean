import BtcLean.Impl.ISA.RV64.Decode.Give
import BtcLean.Impl.ISA.X86.BtcdDecode.Gave
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # Calls that give objects away on x86-64

  A caller owns objects in a pool of ranges. A callee can give some of them away.
  The other objects stay as they are, and the rest of the caller is a run of its
  own.

  Checked claims:

  * `trades`, `gives`: the state behind such a call, and what remains to prove.
  * `leads_trade`: a call that gives ranges away and returns new ones, and the
    rest of the caller.
  * `leads_give`: a call that only gives ranges away, and the rest of the caller.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given Held Now Off Pool World)
open BtcLean.Impl.ISA.RV64.Decode (outside_both)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {sp pc pc' fs : Word} {depth k cost c : Nat} {f g₀ : Flags}
  {w l n rs gs hs ws ws' given given' : List (Word × Nat)} {m₀ m m' : Memory} {r v : Nat → Word}
  {out out' : (Nat → Word) → Memory → Prop}

/-- The state behind a call that gave the ranges `gs` away. The ranges `hs` stay, and the ranges
`new` are new or were parts of `gs`. The rest of the caller has the budget `k'` and may give away
`given'`. -/
theorem trades {t : State}
    (now : Now G.base S ⟨r 4, ws, cost, m₀⟩ sp depth w l n k m)
    (pool : Pool G.base S ⟨r 4, ws, cost, m₀⟩ sp l (gs ++ hs) m) (far : ∀ s ∈ gs, Away s hs)
    (back : Gave G ⟨pc', v, g₀, m', fs⟩ rs gs c out' t) (frozen : Frozen (user G.p) m' t.mem)
    (stores : Changes w m m') (top : v 4 = sp)
    (sub : Covered rs w) (use : Covered rs l) (inner : Covered w l)
    (off : ∀ s ∈ gs, Off G.base s) (wider : ∀ x, Outside ws' x → Outside given x → Outside ws x)
    (link : readLE m (r 4) 8 = readLE m₀ (r 4) 8) (home : (r 4, 8) ∈ l) (clear : Away (r 4, 8) w)
    (next : ∀ q g heap, q 4 = sp + 8#64 → Keeps savedGo q v → Forward q → out' q heap →
      Still S.I S.start heap → G.heap.room m' ≤ G.heap.room heap + c →
      ∃ new k' given', (∀ s ∈ new, Fresh G.base m' heap gs s) ∧
        G.heap.room m' + k' ≤ G.heap.room heap + k ∧
        (∀ x, G.heap.live m₀ x → Outside given x → Outside (gs ++ given') x) ∧
        (Now G.base S ⟨r 4, w ++ (hs ++ new), k', heap⟩ sp depth w l [] k' heap →
          Spares l rs m' heap →
          Pool G.base S ⟨r 4, w ++ (hs ++ new), k', heap⟩ sp l (hs ++ new) heap →
          (∀ s ∈ hs, Same s m heap) → Frozen (user G.p) m' heap →
          Leads G.p G.lib ⟨readLE m' sp 8, q, g, heap, fs⟩
            (Gave G ⟨pc, r, f, heap, fs⟩ (w ++ (hs ++ new)) given' k' out))) :
    Leads G.p G.lib t (Gave G ⟨pc, r, f, m₀, fs⟩ ws' given cost out) := by
  have both := now.with_pool pool
  have was := both.stores (stores.mono fun _ => List.mem_append_left _)
  obtain ⟨at_, pop, same, forward, tls, live, room, tidy, kept, result⟩ := back
  obtain ⟨_, q, g, heap, seg⟩ := t
  change seg = fs at tls
  subst at_ tls top
  dsimp only at live room tidy kept result frozen same pop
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
  obtain ⟨new, k', given', fresh, spent, cover, next⟩ :=
    next q g heap pop same forward result still room
  have world : World G.base S heap := { was.world with
    still := still
    live := fun x own => live x (was.world.live x own) (off_input own)
    stack := fun x low high => live x (was.world.stack x low high) (free fun s mem hit => by
      have := off s mem x hit
      omega)
    tidy := tidy }
  have rooms := was.room
  have enough := was.enough
  dsimp only at rooms enough
  have was_gs {s : Word × Nat} {x : Word} (mem : s ∈ new) (hit : Hits s x)
      (use : G.heap.live m' x) : ∃ t ∈ gs, Hits t x := (fresh s mem x hit).2.2.2 use
  have pool' : Pool G.base S ⟨r 4, w ++ (hs ++ new), k', heap⟩ (v 4) l (hs ++ new) heap := {
    able := fun s mem x hit => by
      rcases List.mem_append.mp mem with mem | mem
      · exact pool.able s (List.mem_append_right _ mem) x hit
      · refine ⟨(fresh s mem x hit).1, (fresh s mem x hit).2.1, fun own => ?_⟩
        obtain ⟨t, one, two⟩ := was_gs mem hit (was.world.live x own)
        exact (pool.able t (List.mem_append_left _ one) x two).2.2 own
    held := fun s mem x hit => by
      rcases List.mem_append.mp mem with mem | mem
      · have h := was.held s (List.mem_append_right _ (List.mem_append_right _ mem)) x hit
        exact ⟨live x h.live (free fun t one other => far t one s mem x other hit), h.user, h.high⟩
      · refine ⟨(fresh s mem x hit).2.2.1, (fresh s mem x hit).2.1, ?_⟩
        by_contra low
        obtain ⟨low, high⟩ := not_or.mp low
        have top := was.stack.high
        obtain ⟨t, one, two⟩ := was_gs mem hit (was.world.stack x (by omega) (by omega))
        have := off t one x two
        omega
    mine := fun s mem x hit _ out =>
      outside_iff.mp out s (List.mem_append_right _ mem) hit
    away := fun s mem t at_ x hit other => by
      rcases List.mem_append.mp mem with mem | mem
      · exact pool.away s (List.mem_append_right _ mem) t at_ x hit other
      · obtain ⟨u, one, two⟩ := was_gs mem hit
          (was.held t (List.mem_append_left _ at_) x other).live
        exact pool.away u (List.mem_append_left _ one) t at_ x two other }
  have spares : Spares l rs m' heap := fun s mem x hit out =>
    kept x (was.held s (List.mem_append_left _ mem) x hit) out (off_gs mem hit)
  have home' : readLE heap (r 4) 8 = readLE m₀ (r 4) 8 := by
    refine (Same.read (r := (r 4, 8)) (a := r 4) (n := 8) (fun x hit => ?_) .refl).trans link
    have out : Outside rs x := in_rs fun s mem other => clear s mem x hit other
    exact (spares (r 4, 8) home x hit out).trans
      (stores x (outside_iff.mpr fun s mem other => clear s mem x hit other))
  refine (next ?_ spares pool' (fun s mem x hit => ?_) frozen).mono fun t h => ?_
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
      at_ := h.at_.trans home'
      top := h.top
      same := h.same
      forward := h.forward
      tls := h.tls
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
        rcases List.mem_append.mp mem with mem | mem
        · exact mine s (List.mem_append_right _ (List.mem_append_right _ mem))
        · intro hit
          obtain ⟨t, at_, other⟩ := was_gs mem hit use
          exact outside_iff.mp one.1 t at_ other
      out := h.out }

/-- The state behind a call that gave the ranges `gs` away and returned nothing new. -/
theorem gives {t : State}
    (now : Now G.base S ⟨r 4, ws, cost, m₀⟩ sp depth w l n k m)
    (pool : Pool G.base S ⟨r 4, ws, cost, m₀⟩ sp l (gs ++ hs) m) (far : ∀ s ∈ gs, Away s hs)
    (back : Gave G ⟨pc', v, g₀, m', fs⟩ rs gs c out' t) (frozen : Frozen (user G.p) m' t.mem)
    (stores : Changes w m m') (top : v 4 = sp)
    (sub : Covered rs w) (use : Covered rs l) (inner : Covered w l) (cheap : c ≤ k)
    (off : ∀ s ∈ gs, Off G.base s)
    (cover : ∀ x, G.heap.live m₀ x → Outside given x → Outside (gs ++ given') x)
    (wider : ∀ x, Outside ws' x → Outside given x → Outside ws x)
    (link : readLE m (r 4) 8 = readLE m₀ (r 4) 8) (home : (r 4, 8) ∈ l) (clear : Away (r 4, 8) w)
    (next : ∀ q g heap, q 4 = sp + 8#64 → Keeps savedGo q v → Forward q →
      Now G.base S ⟨r 4, w ++ hs, k - c, heap⟩ sp depth w l [] (k - c) heap →
      Still S.I S.start heap → Spares l rs m' heap →
      Pool G.base S ⟨r 4, w ++ hs, k - c, heap⟩ sp l hs heap → (∀ s ∈ hs, Same s m heap) →
      out' q heap → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' sp 8, q, g, heap, fs⟩
        (Gave G ⟨pc, r, f, heap, fs⟩ (w ++ hs) given' (k - c) out)) :
    Leads G.p G.lib t (Gave G ⟨pc, r, f, m₀, fs⟩ ws' given cost out) := by
  refine trades now pool far back frozen stores top sub use inner off wider link home clear ?_
  intro q g heap pop same forward result still room
  refine ⟨[], k - c, given', by simp, by omega, cover, ?_⟩
  rw [List.append_nil]
  exact fun now' spares pool' bytes frozen =>
    next q g heap pop same forward now' still spares pool' bytes result frozen

/-- A call that gives the ranges `gs` away and returns the ranges `new`, and the rest of the
caller. -/
theorem leads_trade (now : Now G.base S ⟨r 4, ws, cost, m₀⟩ sp depth w l n k m)
    (pool : Pool G.base S ⟨r 4, ws, cost, m₀⟩ sp l (gs ++ hs) m) (far : ∀ s ∈ gs, Away s hs)
    (call : Leads G.p G.lib ⟨pc', v, g₀, m', fs⟩ (Gave G ⟨pc', v, g₀, m', fs⟩ rs gs c out'))
    (stores : Changes w m m') (top : v 4 = sp) (sub : Covered rs w) (use : Covered rs l)
    (inner : Covered w l) (off : ∀ s ∈ gs, Off G.base s)
    (wider : ∀ x, Outside ws' x → Outside given x → Outside ws x)
    (link : readLE m (r 4) 8 = readLE m₀ (r 4) 8) (home : (r 4, 8) ∈ l) (clear : Away (r 4, 8) w)
    (next : ∀ q g heap, q 4 = sp + 8#64 → Keeps savedGo q v → Forward q → out' q heap →
      Still S.I S.start heap → G.heap.room m' ≤ G.heap.room heap + c →
      ∃ new k' given', (∀ s ∈ new, Fresh G.base m' heap gs s) ∧
        G.heap.room m' + k' ≤ G.heap.room heap + k ∧
        (∀ x, G.heap.live m₀ x → Outside given x → Outside (gs ++ given') x) ∧
        (Now G.base S ⟨r 4, w ++ (hs ++ new), k', heap⟩ sp depth w l [] k' heap →
          Spares l rs m' heap →
          Pool G.base S ⟨r 4, w ++ (hs ++ new), k', heap⟩ sp l (hs ++ new) heap →
          (∀ s ∈ hs, Same s m heap) → Frozen (user G.p) m' heap →
          Leads G.p G.lib ⟨readLE m' sp 8, q, g, heap, fs⟩
            (Gave G ⟨pc, r, f, heap, fs⟩ (w ++ (hs ++ new)) given' k' out))) :
    Leads G.p G.lib ⟨pc', v, g₀, m', fs⟩ (Gave G ⟨pc, r, f, m₀, fs⟩ ws' given cost out) :=
  (call.frozen G.keep).bind fun _ back => trades now pool far back.1 back.2 stores top sub
    use inner off wider link home clear next

/-- A call that gives the ranges `gs` away, and the rest of the caller. -/
theorem leads_give (now : Now G.base S ⟨r 4, ws, cost, m₀⟩ sp depth w l n k m)
    (pool : Pool G.base S ⟨r 4, ws, cost, m₀⟩ sp l (gs ++ hs) m) (far : ∀ s ∈ gs, Away s hs)
    (call : Leads G.p G.lib ⟨pc', v, g₀, m', fs⟩ (Gave G ⟨pc', v, g₀, m', fs⟩ rs gs c out'))
    (stores : Changes w m m') (top : v 4 = sp) (sub : Covered rs w) (use : Covered rs l)
    (inner : Covered w l) (cheap : c ≤ k) (off : ∀ s ∈ gs, Off G.base s)
    (cover : ∀ x, G.heap.live m₀ x → Outside given x → Outside (gs ++ given') x)
    (wider : ∀ x, Outside ws' x → Outside given x → Outside ws x)
    (link : readLE m (r 4) 8 = readLE m₀ (r 4) 8) (home : (r 4, 8) ∈ l) (clear : Away (r 4, 8) w)
    (next : ∀ q g heap, q 4 = sp + 8#64 → Keeps savedGo q v → Forward q →
      Now G.base S ⟨r 4, w ++ hs, k - c, heap⟩ sp depth w l [] (k - c) heap →
      Still S.I S.start heap → Spares l rs m' heap →
      Pool G.base S ⟨r 4, w ++ hs, k - c, heap⟩ sp l hs heap → (∀ s ∈ hs, Same s m heap) →
      out' q heap → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' sp 8, q, g, heap, fs⟩
        (Gave G ⟨pc, r, f, heap, fs⟩ (w ++ hs) given' (k - c) out)) :
    Leads G.p G.lib ⟨pc', v, g₀, m', fs⟩ (Gave G ⟨pc, r, f, m₀, fs⟩ ws' given cost out) :=
  (call.frozen G.keep).bind fun _ back => gives now pool far back.1 back.2 stores top sub use
    inner cheap off cover wider link home clear next

end BtcLean.Impl.ISA.X86.BtcdDecode
