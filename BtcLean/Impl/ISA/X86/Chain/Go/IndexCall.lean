import BtcLean.Impl.ISA.X86.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # Changes of the block index during the run of a Go function

  The map of the nodes and the set of the new nodes are two pools. A change of
  one of them keeps the other.

  Checked claims:
  * `leads_assign`: the call of `mapassign` for the map of the nodes.
  * `leads_mark`: the call of `mapassign_fast64ptr` for the set of the new nodes.
  * `leads_small`: the call of `makemap_small` for a new set.
  * `leads_start` and `leads_next`: the calls of `mapIterStart` and `mapIterNext`
    for this set.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Activation Fresh Given IndexView Now Pool keyAt)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open Wide

variable {G : Program} {S : Given} {A : Activation} {V : IndexView} {sp : Word} {depth k n : Nat}
  {w l new ms hs ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {post : State → Prop}
  {f : List (BitVec 8) → Word} {K : Finset Word} {b : List (BitVec 8)} {x : Word}
  {todo : List Word} {g : Flags} {fs : Word}

/-- `mapassign` returns the place for the value of a key. The place and the other
ranges `rest` of the map replace the ranges `ms`. -/
theorem leads_assign (lib : IndexLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l ms m) (other : Pool G.base S A sp l ks m)
    (apart : ∀ s ∈ ms, Away s ks)
    (map : V.nodes m' (r 3) ms f n) (type : r 0 = nodesType) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 1, 32)] l)
    (cheap : V.total n ≤ k) (shown : Shown (reads G.p) 1 (r 1, 32)) (key : keyAt m' (r 1) 32 = b)
    (far : Away (sp + 8#64, 24) [(r 1, 32)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - V.total n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ rest,
        (Pool G.base S A sp l ((q 0, 8) :: rest) heap ∧ (∀ s ∈ (q 0, 8) :: rest, Away s ks) ∧
          ∀ s ∈ (q 0, 8) :: rest, Fresh G.base A.mem heap ms s) ∧
        Away (q 0, 8) rest ∧ Owned (reads G.p) (writes G.p) 8 (q 0, 8) ∧
        ∀ (heap' : Memory) (v : Word), (∀ s ∈ rest, Same s heap heap') →
          readLE heap' (q 0) 8 = v →
          V.nodes heap' (r 3) ((q 0, 8) :: rest)
            (Function.update f b v) (n + 1)) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x411440#64, r, g, m', fs⟩ post := by
  subst top key
  have ready := ready_pool now pool stores link high clear forward low_zero
    high_zero rfl thread sub use own deep cheap ⟨by
    simpa using far, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 24)]) now pool other apart
    (lib.assign S r g m' fs ms f n type map ready (pool.able) ?_ shown) stores rfl sub use inner
    cheap fun q g' heap top kept forward was after still spares out frozen => ?_
  · intro s mem
    obtain ⟨u, one, part⟩ := own _ (.head _)
    exact fun x hit other => pool.away s mem u one x other (part x hit)
  · obtain ⟨renew, other, same, rest, fresh, out⟩ := out
    exact next q g' heap top kept forward was after still spares
      ⟨other, same, rest, renew _ fresh, out⟩ frozen

/-- `mapassign_fast64ptr` adds a node to the set. The ranges `hs'` of the set
replace the ranges `hs`. -/
theorem leads_mark (lib : IndexLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (other : Pool G.base S A sp l ks m)
    (apart : ∀ s ∈ hs, Away s ks)
    (map : V.marks m' (r 3) hs K) (type : r 0 = marksType) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (cheap : V.total K.card ≤ k)
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - V.total K.card) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ Shown (reads G.p) 1 (q 0, 1) ∧
        (∃ hs', (Pool G.base S A sp l hs' heap ∧ (∀ s ∈ hs', Away s ks) ∧
          ∀ s ∈ hs', Fresh G.base A.mem heap hs s) ∧ V.marks heap (r 3) hs' (insert (r 1) K)) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x412a00#64, r, g, m', fs⟩ post := by
  subst top
  have ready := ready_pool (qs := []) now pool stores link high clear forward low_zero
    high_zero rfl thread sub use
    (fun _ mem => by cases mem) deep cheap ⟨fun _ mem => (nomatch mem), trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 24)]) now pool other apart
    (lib.mark S r g m' fs hs K type map ready pool.able) stores rfl sub use inner
    cheap fun q g' heap top kept forward was after still spares out frozen => ?_
  obtain ⟨renew, other, same, shown, hs', fresh, out⟩ := out
  exact next q g' heap top kept forward was after still spares
    ⟨other, same, shown, hs', renew _ fresh, out⟩ frozen

/-- `makemap_small` returns an empty set. Its ranges are a new pool. -/
theorem leads_small (lib : IndexLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) []) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : G.deep ≤ depth)
    (inner : Covered w l) (cheap : G.fee ≤ k)
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - G.fee) heap → Still S.I S.start heap →
      Spares l [] m' heap →
      (∃ hs, Pool G.base S A sp l hs heap ∧ (∀ s ∈ hs, Fresh G.base A.mem heap [] s) ∧
        V.marks heap (q 0) hs ∅) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x486940#64, r, g, m', fs⟩ post := by
  have none {v : List (Word × Nat)} : Covered [] v := fun _ mem => (nomatch mem)
  refine leads_renew (rs := []) (hs := []) (ks := []) now .nil .nil (fun _ mem => (nomatch mem))
    (lib.small S r g m' fs (leads_ready now stores link high clear forward low_zero high_zero top
      thread none none none deep cheap trivial)) stores
    top none none inner cheap fun q g' heap top kept forward was after still spares out frozen => ?_
  obtain ⟨renew, -, -, hs, fresh, marks⟩ := out
  obtain ⟨pool, -, fresh⟩ := renew hs fresh
  exact next q g' heap top kept forward was after still spares ⟨hs, pool, fresh, marks⟩ frozen

/-- `mapIterStart` begins a loop over the set. -/
theorem leads_start (lib : IndexLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (map : V.marks m' (r 3) hs K) (type : r 0 = marksType)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24), (r 1, 96)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : G.deep ≤ depth)
    (sub : Covered [(sp + 8#64, 24), (r 1, 96)] w) (use : Covered [(sp + 8#64, 24), (r 1, 96)] l)
    (inner : Covered w l) (iter : Owned (reads G.p) (writes G.p) 8 (r 1, 96))
    (zeros : Zeros m' (r 1) 96) (far : Away (sp + 8#64, 24) [(r 1, 96)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24), (r 1, 96)] m' heap →
      Pool G.base S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧
        (∃ todo, (∀ x ∈ todo, x ∈ K) ∧ V.visits heap (r 1) hs todo) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x422680#64, r, g, m', fs⟩ post := by
  subst top
  have ready := ready_pool (qs := []) now pool stores link high clear forward low_zero
    high_zero rfl thread sub use
    (fun _ mem => (nomatch mem)) deep (Nat.zero_le k)
    ⟨by simpa using far, fun _ mem => (nomatch mem), trivial⟩
  exact leads_keep now pool (lib.start S r g m' fs hs K type map ready iter zeros) stores rfl sub
    use inner (Nat.zero_le k) next

/-- `mapIterNext` goes on to the next node. -/
theorem leads_next (lib : IndexLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (visits : V.visits m' (r 0) hs (x :: todo))
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 8), (r 0, 96)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : G.deep ≤ depth)
    (sub : Covered [(sp + 8#64, 8), (r 0, 96)] w) (use : Covered [(sp + 8#64, 8), (r 0, 96)] l)
    (inner : Covered w l) (iter : Owned (reads G.p) (writes G.p) 8 (r 0, 96))
    (far : Away (sp + 8#64, 8) [(r 0, 96)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8), (r 0, 96)] m' heap →
      Pool G.base S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧ V.visits heap (r 0) hs todo →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x4226e0#64, r, g, m', fs⟩ post := by
  subst top
  have ready := ready_pool (qs := []) now pool stores link high clear forward low_zero
    high_zero rfl thread sub use
    (fun _ mem => (nomatch mem)) deep (Nat.zero_le k)
    ⟨by simpa using far, fun _ mem => (nomatch mem), trivial⟩
  exact leads_keep now pool (lib.next S r g m' fs hs x todo visits ready iter) stores
    rfl sub use inner (Nat.zero_le k) next

end BtcLean.Impl.ISA.X86.Go
