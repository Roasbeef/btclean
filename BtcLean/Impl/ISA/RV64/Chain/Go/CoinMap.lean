import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.RV64.WideBlock

/-!
  # Maps from outpoints to coins in the Go runtime

  btcd keeps coins in maps of the type `map[wire.OutPoint]*UtxoEntry`. The proofs do not look
  inside these maps. They only use a relation between the memory and the contents.

  Each field of `CoinMapLibrary` is the theorem that a proof of the machine code of the
  function would give. The addresses are those of the linked binary. The bound `total` assumes
  that the random hash function spreads the keys.

  Checked claims:
  * `leads_coinFind`, `leads_coinHas`: the calls of `mapaccess1` and `mapaccess2`.
  * `leads_coinAssign`: the call of `mapassign`.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The type `map[wire.OutPoint]*UtxoEntry`. -/
abbrev coinMapType : Word := 0x4db760#64

/-- How the runtime stores a map from outpoints to addresses. -/
structure CoinMapView where
  /-- The map at `p` gives `f k` for the key `k`. It lies in the ranges `ms` and has at most
  `n` keys. -/
  holds : (m : Memory) → (p : Word) → (ms : List (Word × Nat)) →
    (f : List (BitVec 8) → Option Word) → (n : Nat) → Prop
  /-- One more key takes at most this much from the heap for a map with `n` keys. -/
  total : Nat → Nat

/-- What the proofs use about such a relation. It does not depend on the machine. -/
structure CoinMapRules (V : CoinMapView) : Prop where
  /-- The number of keys is a bound. -/
  more : ∀ {m p ms f n n'}, V.holds m p ms f n → n ≤ n' → V.holds m p ms f n'
  /-- Only the ranges of the map matter. -/
  same : ∀ {m m' p ms f n}, V.holds m p ms f n → (∀ s ∈ ms, Same s m m') → V.holds m' p ms f n

/-- The functions for these maps. -/
structure CoinMapLibrary (G : Program) (V : CoinMapView) : Prop where
  /-- More keys take more memory. -/
  mono : Monotone V.total
  /-- The number of keys is a bound. -/
  more : ∀ {m p ms f n n'}, V.holds m p ms f n → n ≤ n' → V.holds m p ms f n'
  /-- Only the ranges of the map matter. -/
  same : ∀ {m m' p ms f n}, V.holds m p ms f n → (∀ s ∈ ms, Same s m m') → V.holds m' p ms f n
  /-- `mapaccess1` returns the address of the value of the key at X12. The value is zero if
  the map at X11 does not have the key. -/
  find : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (n : Nat),
    r 10 = coinMapType → V.holds m (r 11) ms f n →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 36) :: ms) G.deep 0 →
    Shown G.p.readable 1 (r 12, 36) →
    Leads G.p G.lib ⟨0x1d118#64, r, m⟩
      (Returned G ⟨0x1d118#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q heap =>
        Shown G.p.readable 8 (q 10, 8) ∧
          readLE heap (q 10) 8 = (f (keyAt m (r 12) 36)).getD 0#64)
  /-- `mapaccess2` also says in X11 whether the map has the key. -/
  has : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (n : Nat),
    r 10 = coinMapType → V.holds m (r 11) ms f n →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 36) :: ms) G.deep 0 →
    Shown G.p.readable 1 (r 12, 36) →
    Leads G.p G.lib ⟨0x1d390#64, r, m⟩
      (Returned G ⟨0x1d390#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q heap =>
        Shown G.p.readable 8 (q 10, 8) ∧
          readLE heap (q 10) 8 = (f (keyAt m (r 12) 36)).getD 0#64 ∧
          q 11 = if (f (keyAt m (r 12) 36)).isSome then 1#64 else 0#64)
  /-- `mapassign` returns the address of the value of the key at X12. The map at X11 has the
  key as soon as the caller has stored a value there. The storage of the map may be new. -/
  assign : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (n : Nat),
    r 10 = coinMapType → V.holds m (r 11) ms f n →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 36) :: ms) G.deep (V.total n) →
    (∀ s ∈ ms, Able G S s) → Away (r 12, 36) ms → Shown G.p.readable 1 (r 12, 36) →
    Leads G.p G.lib ⟨0x1d610#64, r, m⟩
      (Returned G ⟨0x1d610#64, r, m⟩ ((r 2 + 8#64, 24) :: ms) (V.total n) fun q heap =>
        ∃ rest, (∀ s ∈ (q 10, 8) :: rest, Fresh G m heap ms s) ∧ Away (q 10, 8) rest ∧
          Owned G.p.readable G.p.writable 8 (q 10, 8) ∧
          ∀ (heap' : Memory) (w : Word), (∀ s ∈ rest, Same s heap heap') →
            readLE heap' (q 10) 8 = w →
            V.holds heap' (r 11) ((q 10, 8) :: rest)
              (Function.update f (keyAt m (r 12) 36) (some w)) (n + 1))
  /-- `makemap_small` returns an empty map. -/
  small : ∀ (S : Given) (r : Nat → Word) (m : Memory), Ready G S r m [] [] G.deep G.fee →
    Leads G.p G.lib ⟨0x7a688#64, r, m⟩
      (Returned G ⟨0x7a688#64, r, m⟩ [] G.fee fun q heap =>
        ∃ ms, (∀ s ∈ ms, Fresh G m heap [] s) ∧ V.holds heap (q 10) ms (fun _ => none) 0)

instance {G : Program} {V : CoinMapView} : CoeOut (CoinMapLibrary G V) (CoinMapRules V) :=
  ⟨fun lib => ⟨lib.more, lib.same⟩⟩

variable {G : Program} {S : Given} {A : Activation} {V : CoinMapView} {sp : Word}
  {depth k n : Nat} {w l new ms ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word}
  {post : State → Prop} {f : List (BitVec 8) → Option Word} {b : List (BitVec 8)}

/-- `mapaccess1` looks for a key. The map is a part of the pool. -/
theorem leads_coinFind (lib : CoinMapLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l (ms ++ ks) m) (map : V.holds m' (r 11) ms f n)
    (type : r 10 = coinMapType) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 12, 36)] l)
    (shown : Shown G.p.readable 1 (r 12, 36)) (key : keyAt m' (r 12) 36 = b)
    (far : Away (sp + 8#64, 24) [(r 12, 36)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l (ms ++ ks) heap ∧ (∀ s ∈ ms ++ ks, Same s m heap) ∧
        Shown G.p.readable 8 (q 10, 8) ∧ readLE heap (q 10) 8 = (f b).getD 0#64 →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d118#64, r, m'⟩ post := by
  subst top key
  have ready := now.ready_pool pool.split.1 stores link rfl thread sub use own deep
    (Nat.zero_le k) ⟨by simpa using far, trivial⟩
  exact leads_keep now pool (lib.find S r m' ms f n type map ready shown) stores rfl thread
    sub use inner (Nat.zero_le k) next

/-- `mapaccess2` also says whether the map has the key. -/
theorem leads_coinHas (lib : CoinMapLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l (ms ++ ks) m) (map : V.holds m' (r 11) ms f n)
    (type : r 10 = coinMapType) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 12, 36)] l)
    (shown : Shown G.p.readable 1 (r 12, 36)) (key : keyAt m' (r 12) 36 = b)
    (far : Away (sp + 8#64, 24) [(r 12, 36)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l (ms ++ ks) heap ∧ (∀ s ∈ ms ++ ks, Same s m heap) ∧
        Shown G.p.readable 8 (q 10, 8) ∧ readLE heap (q 10) 8 = (f b).getD 0#64 ∧
        q 11 = (if (f b).isSome then 1#64 else 0#64) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d390#64, r, m'⟩ post := by
  subst top key
  have ready := now.ready_pool pool.split.1 stores link rfl thread sub use own deep
    (Nat.zero_le k) ⟨by simpa using far, trivial⟩
  exact leads_keep now pool (lib.has S r m' ms f n type map ready shown) stores rfl thread
    sub use inner (Nat.zero_le k) next

/-- `mapassign` returns the place for the value of a key. The place and the other
ranges `rest` of the map replace the ranges `ms`. -/
theorem leads_coinAssign (lib : CoinMapLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l ms m) (other : Pool G S A sp l ks m) (apart : ∀ s ∈ ms, Away s ks)
    (map : V.holds m' (r 11) ms f n) (type : r 10 = coinMapType) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 12, 36)] l)
    (cheap : V.total n ≤ k) (shown : Shown G.p.readable 1 (r 12, 36)) (key : keyAt m' (r 12) 36 = b)
    (far : Away (sp + 8#64, 24) [(r 12, 36)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - V.total n) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ rest,
        (Pool G S A sp l ((q 10, 8) :: rest) heap ∧ (∀ s ∈ (q 10, 8) :: rest, Away s ks) ∧
          ∀ s ∈ (q 10, 8) :: rest, Fresh G A.mem heap ms s) ∧
        Away (q 10, 8) rest ∧ Owned G.p.readable G.p.writable 8 (q 10, 8) ∧
        ∀ (heap' : Memory) (v : Word), (∀ s ∈ rest, Same s heap heap') →
          readLE heap' (q 10) 8 = v →
          V.holds heap' (r 11) ((q 10, 8) :: rest)
            (Function.update f b (some v)) (n + 1)) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d610#64, r, m'⟩ post := by
  subst top key
  have ready := now.ready_pool pool stores link rfl thread sub use own deep cheap ⟨by
    simpa using far, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24)]) now pool other apart
    (lib.assign S r m' ms f n type map ready (pool.able) ?_ shown) stores rfl thread sub use inner
    cheap fun q heap top thread was after still spares out frozen => ?_
  · intro s mem
    obtain ⟨u, one, part⟩ := own _ (.head _)
    exact fun x hit other => pool.away s mem u one x other (part x hit)
  · obtain ⟨renew, other, same, rest, fresh, out⟩ := out
    exact next q heap top thread was after still spares ⟨other, same, rest, renew _ fresh, out⟩
      frozen

end BtcLean.Impl.ISA.RV64.Go
