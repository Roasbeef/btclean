import BtcLean.Impl.ISA.BlockRules.CoinNeed
import BtcLean.Impl.ISA.RV64.Chain.Go.HashKey
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.WideBlock
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # Maps from ids to positions in the Go runtime

  btcd keeps the positions of the transactions of a block in a map of the type
  `map[chainhash.Hash]int`. The proofs do not look inside the map. They only use a relation
  between the memory and the contents.

  Each field of `PlaceLibrary` is the theorem that a proof of the machine code of the
  function would give. The addresses are those of the linked binary. The bound `total` assumes
  that the random hash function spreads the keys.

  Checked claims:
  * `PlacesIn.set`: the map with one more key has the position of one more transaction.
  * `leads_placeHas`: the call of `mapaccess2`.
  * `leads_placeAssign`: the call of `mapassign`.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The type `map[chainhash.Hash]int`. -/
abbrev placeMapType : Word := 0x4dbe60#64

/-- How the runtime stores a map from ids to positions. -/
structure PlaceView where
  /-- The map at `p` gives `f k` for the key `k`. It lies in the ranges `ms` and has at most
  `n` keys. -/
  holds : (m : Memory) → (p : Word) → (ms : List (Word × Nat)) →
    (f : List (BitVec 8) → Option Word) → (n : Nat) → Prop
  /-- One more key takes at most this much from the heap for a map with `n` keys. -/
  total : Nat → Nat

/-- The functions for these maps. -/
structure PlaceLibrary (G : Program) (V : PlaceView) : Prop where
  /-- More keys take more memory. -/
  mono : Monotone V.total
  /-- Only the ranges of the map matter. -/
  same : ∀ {m m' p ms f n}, V.holds m p ms f n → (∀ s ∈ ms, Same s m m') → V.holds m' p ms f n
  /-- The compiler sets up a small map without the runtime. The header at `p` has a pointer to
  an empty group at `d`. Its second word is any number. -/
  empty : ∀ {m p d}, Apart (p, 48) (d, 328) → readLE m p 8 = 0#64 →
    readLE m (p + 16#64) 8 = d → Zeros m (p + 24#64) 24 →
    readLE m d 8 = 0x8080808080808080#64 → Zeros m (d + 8#64) 320 →
    V.holds m p [(p, 48), (d, 328)] (fun _ => none) 0
  /-- `mapaccess2` returns the address of the value of the key at X12. X11 says whether the map
  at X11 has the key. -/
  has : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (n : Nat),
    r 10 = placeMapType → V.holds m (r 11) ms f n →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 32) :: ms) G.deep 0 →
    Shown G.p.readable 1 (r 12, 32) →
    Leads G.p G.lib ⟨0x1d390#64, r, m⟩
      (Returned G ⟨0x1d390#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q heap =>
        Shown G.p.readable 8 (q 10, 8) ∧
          readLE heap (q 10) 8 = (f (keyAt m (r 12) 32)).getD 0#64 ∧
          q 11 = if (f (keyAt m (r 12) 32)).isSome then 1#64 else 0#64)
  /-- `mapassign` returns the address of the value of the key at X12. The map at X11 has the
  key as soon as the caller has stored a value there. The storage of the map may be new. -/
  assign : ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Option Word) (n : Nat),
    r 10 = placeMapType → V.holds m (r 11) ms f n →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 32) :: ms) G.deep (V.total n) →
    (∀ s ∈ ms, Able G S s) → Away (r 12, 32) ms → Shown G.p.readable 1 (r 12, 32) →
    Leads G.p G.lib ⟨0x1d610#64, r, m⟩
      (Returned G ⟨0x1d610#64, r, m⟩ ((r 2 + 8#64, 24) :: ms) (V.total n) fun q heap =>
        ∃ rest, (∀ s ∈ (q 10, 8) :: rest, Fresh G m heap ms s) ∧ Away (q 10, 8) rest ∧
          Owned G.p.readable G.p.writable 8 (q 10, 8) ∧
          ∀ (heap' : Memory) (w : Word), (∀ s ∈ rest, Same s heap heap') →
            readLE heap' (q 10) 8 = w →
            V.holds heap' (r 11) ((q 10, 8) :: rest)
              (Function.update f (keyAt m (r 12) 32) (some w)) (n + 1))

/-- The contents `f` of a map are these positions. -/
def PlacesIn (f : List (BitVec 8) → Option Word) (g : Hash256 → Option Nat) : Prop :=
  ∀ h, f (hashKey h) = (g h).map (BitVec.ofNat 64)

variable {G : Program} {S : Given} {A : Activation} {V : PlaceView} {sp : Word}
  {depth k n : Nat} {w l new ms ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word}
  {post : State → Prop} {f : List (BitVec 8) → Option Word} {b : List (BitVec 8)}

/-- One more position. -/
theorem PlacesIn.set {g : Hash256 → Option Nat} (h : PlacesIn f g) (x : Hash256) (i : Nat) :
    PlacesIn (Function.update f (hashKey x) (some (BitVec.ofNat 64 i)))
      (Function.update g x (some i)) := fun y => by
  by_cases eq : y = x
  · subst eq
    rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne eq, Function.update_of_ne fun same => eq (hashKey_injective same)]
    exact h y

/-- `mapaccess2` looks for a key. The key is an input or lies in a range that the caller
knows. -/
theorem leads_placeHas (lib : PlaceLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l (ms ++ ks) m) (map : V.holds m' (r 11) ms f n)
    (type : r 10 = placeMapType) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 12, 32)] l)
    (shown : Shown G.p.readable 1 (r 12, 32)) (key : keyAt m' (r 12) 32 = b)
    (far : Away (sp + 8#64, 24) [(r 12, 32)])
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

/-- `mapassign` returns the place for the value of a key. The place and the other ranges `rest`
of the map replace the ranges `ms`. The key lies in one of the ranges `ks`. -/
theorem leads_placeAssign (lib : PlaceLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l ms m) (other : Pool G S A sp l ks m) (apart : ∀ s ∈ ms, Away s ks)
    (map : V.holds m' (r 11) ms f n) (type : r 10 = placeMapType) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : (r 12, 32) ∈ ks)
    (cheap : V.total n ≤ k) (shown : Shown G.p.readable 1 (r 12, 32)) (key : keyAt m' (r 12) 32 = b)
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
  have ready := now.ready_pool (qs := []) ((other.sub fun s mem =>
    List.mem_singleton.mp mem ▸ own).join pool) stores link rfl thread sub use
    (fun _ mem => nomatch mem) deep cheap ⟨away_nil, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24)]) now pool other apart
    (lib.assign S r m' ms f n type map ready (pool.able) ?_ shown) stores rfl thread sub use inner
    cheap fun q heap top thread was after still spares out frozen => ?_
  · exact fun s mem => (apart s mem _ own).symm
  · obtain ⟨renew, other, same, rest, fresh, out⟩ := out
    exact next q heap top thread was after still spares ⟨other, same, rest, renew _ fresh, out⟩
      frozen

end BtcLean.Impl.ISA.RV64.Go
