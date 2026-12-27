import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # A new value for an object in a pool

  If the garbage collector is marking, compiled Go code calls `wbMove` before it copies a
  value with pointers. Here the object that gets the value is a part of a pool.

  Checked claims:
  * `leads_moveInto`: this call keeps the pool.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now Pool)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k n : Nat}
  {w l new hs : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {s : Word × Nat}
  {post : State → Prop}
  {g : Flags} {fs : Word}

/-- The object at RBX is a part of the pool, and the function has the value at RCX. -/
theorem leads_moveInto (rt : Runtime G) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (mem : s ∈ hs) (part : Part (r 3, n) s)
    (own : Within S.I (r 0, 48)) (size : readLE S.start (r 0) 8 = BitVec.ofNat 64 n)
    (few : n ≤ 4096) (shown : Shown (reads G.p) 8 (r 3, n))
    (shown' : Shown (reads G.p) 8 (r 1, n)) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (value : Covered [(r 1, n)] l)
    (far : Away (sp + 8#64, 24) [(r 1, n)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x4223c0#64, r, g, m', fs⟩ post := by
  subst top
  have left {v : List (Word × Nat)} {u : List (Word × Nat)} (h : Covered v u) :
      Covered v (u ++ hs) := fun s mem => by
    obtain ⟨q, one, part⟩ := h s mem
    exact ⟨q, List.mem_append_left _ one, part⟩
  have ready : Ready G S r m' [(r 4 + 8#64, 24)] [(r 3, n), (r 1, n)] G.deep 0 := by
    refine leads_ready (now.with_pool pool) (stores.mono fun _ => List.mem_append_left _) link
      high clear forward low_zero high_zero rfl thread (left sub) (left use)
      (List.forall_mem_cons.mpr ⟨⟨s, List.mem_append_right _ mem, part⟩, left value⟩) deep
      (Nat.zero_le _) ⟨away_cons (fun x one two => ?_) far, trivial⟩
    obtain ⟨u, here, part'⟩ := use _ (.head _)
    exact pool.away s mem u here x (part x two) (part' x one)
  exact leads_keep now pool (rt.barrierMove S r g m' fs n ready own size few shown shown') stores
    rfl sub use inner (Nat.zero_le _) fun q g heap top same forward was after still spares out =>
      next q g heap top same forward was after still spares ⟨out.1, out.2.1⟩

end BtcLean.Impl.ISA.X86.Go
