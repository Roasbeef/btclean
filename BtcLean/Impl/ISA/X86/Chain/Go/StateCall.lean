import BtcLean.Impl.ISA.RV64.Chain.Go.StateCall
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.Go.StateLibrary

/-!
  # The states of the deployments during the run of a Go function on x86-64

  The caller owns the map of the states. Its ranges are a pool during the run.

  Checked claims:
  * `leads_recall`: the call of `mapaccess2` looks for the state of a block.
  * `leads_remember`: the call of `mapassign` returns the place for a new state.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Fresh Given Now Pool Pool.input StateView keyAt)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : RV64.Go.Activation} {W : StateView} {sp fs : Word}
  {depth k : Nat} {w l new ms : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {f : Flags}
  {post : State → Prop} {c : Finmap fun _ : List (BitVec 8) => Nat} {b : List (BitVec 8)}

/-- `mapaccess2` looks for the state of a block. The key is an input. -/
theorem leads_recall (lib : StateLibrary G W) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l ms m) (map : W.holds m' (r 3) ms c) (type : r 0 = statesType)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : G.deep ≤ depth) (clear : Away (sp, 8) [(sp + 8#64, 24)])
    (sub : Covered [(sp + 8#64, 24)] w) (use : Covered [(sp + 8#64, 24)] l)
    (inner : Covered w l) (own : Within S.I (r 1, 32)) (shown : Shown (reads G.p) 1 (r 1, 32))
    (key : keyAt m' (r 1) 32 = b)
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' → Now G.base S A sp depth w l new k heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l ms heap ∧ (∀ s ∈ ms, Same s m heap) ∧ W.holds heap (r 3) ms c ∧
        Shown (reads G.p) 1 (q 0, 1) ∧
        (q 3).setWidth 8 = (if (c.lookup b).isSome then 1#8 else 0#8) ∧
        (∀ s ∈ c.lookup b, readLE heap (q 0) 1 = BitVec.ofNat 64 s) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x411140#64, r, f, m', fs⟩ post := by
  subst top key
  have now' := now.input own
  have pool' := pool.input own
  have ready := ready_pool (rs := [(r 4 + 8#64, 24)]) (qs := [(r 1, 32)]) (d := G.deep)
    (cost := 0) (r := r) now' pool' stores link high clear forward low_zero high_zero rfl
    thread sub
    (fun s mem => by
      obtain ⟨q, one, part⟩ := use s mem
      exact ⟨q, .tail _ one, part⟩) (fun s mem => ⟨s, by
      rw [List.mem_singleton.mp mem]
      exact .head _, .refl⟩) deep (Nat.zero_le k) ⟨fun s mem => by
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨q, one, part⟩ := sub _ (.head _)
      exact fun x hit other => (now.able q one x (part x hit)).2.2 (own x other), trivial⟩
  refine leads_keep now pool (lib.find S r f m' fs ms c type map ready shown) stores rfl sub use
    inner (Nat.zero_le k) fun q g heap top same' forward was after still spares out frozen => ?_
  obtain ⟨after', same, elem, found, value⟩ := out
  exact next q g heap top same' forward was after still spares ⟨after', same, lib.same map
    fun s mem x hit => (same s mem x hit).trans (pool.same inner stores s mem x hit).symm, elem,
    found, value⟩ frozen

/-- `mapassign` returns the place for the state of a block. The place and the other ranges
`rest` of the map replace the ranges `ms`. The key is an input. -/
theorem leads_remember (lib : StateLibrary G W) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l ms m) (map : W.holds m' (r 3) ms c) (type : r 0 = statesType)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : G.deep ≤ depth) (clear : Away (sp, 8) [(sp + 8#64, 24)])
    (sub : Covered [(sp + 8#64, 24)] w) (use : Covered [(sp + 8#64, 24)] l)
    (inner : Covered w l) (own : Within S.I (r 1, 32)) (cheap : W.total c.keys.card ≤ k)
    (shown : Shown (reads G.p) 1 (r 1, 32)) (key : keyAt m' (r 1) 32 = b)
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - W.total c.keys.card) heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 24)] m' heap →
      (∃ rest, (Pool G.base S A sp l ((q 0, 1) :: rest) heap ∧
          ∀ s ∈ (q 0, 1) :: rest, Fresh G.base A.mem heap ms s) ∧
        Away (q 0, 1) rest ∧ Owned (reads G.p) (writes G.p) 1 (q 0, 1) ∧
        ∀ (heap' : Memory) (s : Nat), (∀ s ∈ rest, Same s heap heap') →
          readLE heap' (q 0) 1 = BitVec.ofNat 64 s → s < 256 →
          W.holds heap' (r 3) ((q 0, 1) :: rest) (c.insert b s)) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x411440#64, r, f, m', fs⟩ post := by
  subst top key
  have now' := now.input own
  have pool' := pool.input own
  have ready := ready_pool (rs := [(r 4 + 8#64, 24)]) (qs := [(r 1, 32)]) (d := G.deep)
    (cost := W.total c.keys.card) (r := r) now' pool' stores link high clear forward low_zero
    high_zero rfl thread sub
    (fun s mem => by
      obtain ⟨q, one, part⟩ := use s mem
      exact ⟨q, .tail _ one, part⟩) (fun s mem => ⟨s, by
      rw [List.mem_singleton.mp mem]
      exact .head _, .refl⟩) deep cheap ⟨fun s mem => by
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨q, one, part⟩ := sub _ (.head _)
      exact fun x hit other => (now.able q one x (part x hit)).2.2 (own x other), trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 24)]) now pool (ks := []) .nil
    (fun _ _ _ mem => (nomatch mem))
    (lib.assign S r f m' fs ms c type map ready pool.able (pool.away_input own) shown) stores rfl
    sub use inner cheap fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, -, -, rest, fresh, out⟩ := out
  obtain ⟨after', -, fresh'⟩ := renew _ fresh
  exact next q g heap top same forward was after still spares ⟨rest, ⟨after', fresh'⟩, out⟩ frozen

end BtcLean.Impl.ISA.X86.Go
