import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMap
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # Maps from outpoints to coins in the Go runtime on x86-64

  btcd keeps coins in maps of the type `map[wire.OutPoint]*UtxoEntry`. The proofs do not look
  inside these maps. They only use a relation between the memory and the contents.

  Each field of `CoinMapLibrary` is the theorem that a proof of the machine code of the
  function would give. The addresses are those of the linked binary. The bound `total` assumes
  that the random hash function spreads the keys.

  Checked claims:
  * `leads_coinFind`, `leads_coinHas`: the calls of `mapaccess1` and `mapaccess2`.
  * `leads_coinAssign`: the call of `mapassign`.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation CoinMapRules CoinMapView Fresh Given Now Pool keyAt)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The type `map[wire.OutPoint]*UtxoEntry`. -/
abbrev coinMapType : Word := 0xa0f4a0#64

/-- The functions for these maps. -/
structure CoinMapLibrary (G : Program) (V : CoinMapView) : Prop where
  /-- More keys take more memory. -/
  mono : Monotone V.total
  /-- The number of keys is a bound. -/
  more : ∀ {m p ms f n n'}, V.holds m p ms f n → n ≤ n' → V.holds m p ms f n'
  /-- Only the ranges of the map matter. -/
  same : ∀ {m m' p ms f n}, V.holds m p ms f n → (∀ s ∈ ms, Same s m m') → V.holds m' p ms f n
  /-- `mapaccess1` returns the address of the value of the key at RCX. The value is zero if
  the map at RBX does not have the key. -/
  find : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (n : Nat),
    r 0 = coinMapType → V.holds m (r 3) ms f n →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, 36) :: ms) G.deep 0 →
    Shown (reads G.p) 1 (r 1, 36) →
    Leads G.p G.lib ⟨0x410e80#64, r, g, m, fs⟩
      (Returned G ⟨0x410e80#64, r, g, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q heap =>
        Shown (reads G.p) 8 (q 0, 8) ∧
          readLE heap (q 0) 8 = (f (keyAt m (r 1) 36)).getD 0#64)
  /-- `mapaccess2` also says in RBX whether the map has the key. -/
  has : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (n : Nat),
    r 0 = coinMapType → V.holds m (r 3) ms f n →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, 36) :: ms) G.deep 0 →
    Shown (reads G.p) 1 (r 1, 36) →
    Leads G.p G.lib ⟨0x411140#64, r, g, m, fs⟩
      (Returned G ⟨0x411140#64, r, g, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q heap =>
        Shown (reads G.p) 8 (q 0, 8) ∧
          readLE heap (q 0) 8 = (f (keyAt m (r 1) 36)).getD 0#64 ∧
          (q 3).setWidth 8 = if (f (keyAt m (r 1) 36)).isSome then 1#8 else 0#8)
  /-- `mapassign` returns the address of the value of the key at RCX. The map at RBX has the
  key as soon as the caller has stored a value there. The storage of the map may be new. -/
  assign : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (n : Nat),
    r 0 = coinMapType → V.holds m (r 3) ms f n →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, 36) :: ms) G.deep (V.total n) →
    (∀ s ∈ ms, Able G.base S s) → Away (r 1, 36) ms → Shown (reads G.p) 1 (r 1, 36) →
    Leads G.p G.lib ⟨0x411440#64, r, g, m, fs⟩
      (Returned G ⟨0x411440#64, r, g, m, fs⟩ ((r 4 + 8#64, 24) :: ms) (V.total n)
        fun q heap =>
        ∃ rest, (∀ s ∈ (q 0, 8) :: rest, Fresh G.base m heap ms s) ∧ Away (q 0, 8) rest ∧
          Owned (reads G.p) (writes G.p) 8 (q 0, 8) ∧
          ∀ (heap' : Memory) (w : Word), (∀ s ∈ rest, Same s heap heap') →
            readLE heap' (q 0) 8 = w →
            V.holds heap' (r 3) ((q 0, 8) :: rest)
              (Function.update f (keyAt m (r 1) 36) (some w)) (n + 1))
  /-- `makemap_small` returns an empty map. -/
  small : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word),
    Ready G S r m [] [] G.deep G.fee →
    Leads G.p G.lib ⟨0x486940#64, r, g, m, fs⟩
      (Returned G ⟨0x486940#64, r, g, m, fs⟩ [] G.fee fun q heap =>
        ∃ ms, (∀ s ∈ ms, Fresh G.base m heap [] s) ∧ V.holds heap (q 0) ms (fun _ => none) 0)

instance {G : Program} {V : CoinMapView} : CoeOut (CoinMapLibrary G V) (CoinMapRules V) :=
  ⟨fun lib => ⟨lib.mono, lib.more, lib.same⟩⟩

variable {G : Program} {g : Flags} {fs : Word} {S : Given} {A : Activation} {V : CoinMapView}
  {sp : Word} {depth k n : Nat} {w l new ms ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word}
  {post : State → Prop} {f : List (BitVec 8) → Option Word} {b : List (BitVec 8)}

/-- `mapaccess1` looks for a key. The map is a part of the pool. -/
theorem leads_coinFind (lib : CoinMapLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l (ms ++ ks) m) (map : V.holds m' (r 3) ms f n)
    (type : r 0 = coinMapType) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 1, 36)] l)
    (shown : Shown (reads G.p) 1 (r 1, 36)) (key : keyAt m' (r 1) 36 = b)
    (far : Away (sp + 8#64, 24) [(r 1, 36)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l (ms ++ ks) heap ∧ (∀ s ∈ ms ++ ks, Same s m heap) ∧
        Shown (reads G.p) 8 (q 0, 8) ∧ readLE heap (q 0) 8 = (f b).getD 0#64 →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x410e80#64, r, g, m', fs⟩ post := by
  subst top key
  have ready := ready_pool now pool.split.1 stores link high clear forward low_zero high_zero rfl
    thread sub use own deep (Nat.zero_le k) ⟨by simpa using far, trivial⟩
  exact leads_keep now pool (lib.find S r g m' fs ms f n type map ready shown) stores rfl
    sub use inner (Nat.zero_le k) next

/-- `mapaccess2` also says whether the map has the key. -/
theorem leads_coinHas (lib : CoinMapLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l (ms ++ ks) m) (map : V.holds m' (r 3) ms f n)
    (type : r 0 = coinMapType) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 1, 36)] l)
    (shown : Shown (reads G.p) 1 (r 1, 36)) (key : keyAt m' (r 1) 36 = b)
    (far : Away (sp + 8#64, 24) [(r 1, 36)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l (ms ++ ks) heap ∧ (∀ s ∈ ms ++ ks, Same s m heap) ∧
        Shown (reads G.p) 8 (q 0, 8) ∧ readLE heap (q 0) 8 = (f b).getD 0#64 ∧
        (q 3).setWidth 8 = (if (f b).isSome then 1#8 else 0#8) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x411140#64, r, g, m', fs⟩ post := by
  subst top key
  have ready := ready_pool now pool.split.1 stores link high clear forward low_zero high_zero rfl
    thread sub use own deep (Nat.zero_le k) ⟨by simpa using far, trivial⟩
  exact leads_keep now pool (lib.has S r g m' fs ms f n type map ready shown) stores rfl
    sub use inner (Nat.zero_le k) next

/-- `mapassign` returns the place for the value of a key. The place and the other
ranges `rest` of the map replace the ranges `ms`. -/
theorem leads_coinAssign (lib : CoinMapLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l ms m) (other : Pool G.base S A sp l ks m)
    (apart : ∀ s ∈ ms, Away s ks)
    (map : V.holds m' (r 3) ms f n) (type : r 0 = coinMapType) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 1, 36)] l)
    (cheap : V.total n ≤ k) (shown : Shown (reads G.p) 1 (r 1, 36)) (key : keyAt m' (r 1) 36 = b)
    (far : Away (sp + 8#64, 24) [(r 1, 36)])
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
          V.holds heap' (r 3) ((q 0, 8) :: rest)
            (Function.update f b (some v)) (n + 1)) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x411440#64, r, g, m', fs⟩ post := by
  subst top key
  have ready := ready_pool now pool stores link high clear forward low_zero high_zero rfl
    thread sub use own deep cheap ⟨by simpa using far, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 24)]) now pool other apart
    (lib.assign S r g m' fs ms f n type map ready (pool.able) ?_ shown) stores rfl sub use inner
    cheap fun q g heap top same forward was after still spares out frozen => ?_
  · intro s mem
    obtain ⟨u, one, part⟩ := own _ (.head _)
    exact fun x hit other => pool.away s mem u one x other (part x hit)
  · obtain ⟨renew, other, bytes, rest, fresh, out⟩ := out
    exact next q g heap top same forward was after still spares
      ⟨other, bytes, rest, renew _ fresh, out⟩ frozen

end BtcLean.Impl.ISA.X86.Go
