import BtcLean.Impl.ISA.RV64.Chain.Go.PlaceMap
import BtcLean.Impl.ISA.BlockRules.CoinNeed
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit

/-!
  # Maps from ids to positions in the Go runtime on x86-64

  The relation between the memory and the contents is that of the RV64 files. Each field of
  `PlaceLibrary` is the theorem that a proof of the machine code of the function would give. The
  addresses are those of the linked binary. The bound `total` assumes that the random hash
  function spreads the keys.

  Checked claims:
  * `leads_placeHas`: the call of `mapaccess2`.
  * `leads_placeAssign`: the call of `mapassign`.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation Fresh Given Now PlaceView Pool keyAt key_same)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The type `map[chainhash.Hash]int`. -/
abbrev placeMapType : Word := 0xa031c0#64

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
  /-- `mapaccess2` returns the address of the value of the key at RCX. The low byte of RBX says
  whether the map at RBX has the key. -/
  has : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (n : Nat),
    r 0 = placeMapType → V.holds m (r 3) ms f n →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, 32) :: ms) G.deep 0 →
    Shown (reads G.p) 1 (r 1, 32) →
    Leads G.p G.lib ⟨0x410de0#64, r, g, m, fs⟩
      (Returned G ⟨0x410de0#64, r, g, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q heap =>
        Shown (reads G.p) 8 (q 0, 8) ∧
          readLE heap (q 0) 8 = (f (keyAt m (r 1) 32)).getD 0#64 ∧
          (q 3).setWidth 8 = if (f (keyAt m (r 1) 32)).isSome then 1#8 else 0#8)
  /-- `mapassign` returns the address of the value of the key at RCX. The map at RBX has the
  key as soon as the caller has stored a value there. The storage of the map may be new. -/
  assign : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (ms : List (Word × Nat)) (f : List (BitVec 8) → Option Word) (n : Nat),
    r 0 = placeMapType → V.holds m (r 3) ms f n →
    Ready G S r m [(r 4 + 8#64, 24)] ((r 1, 32) :: ms) G.deep (V.total n) →
    (∀ s ∈ ms, Able G.base S s) → Away (r 1, 32) ms → Shown (reads G.p) 1 (r 1, 32) →
    Leads G.p G.lib ⟨0x4110e0#64, r, g, m, fs⟩
      (Returned G ⟨0x4110e0#64, r, g, m, fs⟩ ((r 4 + 8#64, 24) :: ms) (V.total n) fun q heap =>
        ∃ rest, (∀ s ∈ (q 0, 8) :: rest, Fresh G.base m heap ms s) ∧ Away (q 0, 8) rest ∧
          Owned (reads G.p) (writes G.p) 8 (q 0, 8) ∧
          ∀ (heap' : Memory) (w : Word), (∀ s ∈ rest, Same s heap heap') →
            readLE heap' (q 0) 8 = w →
            V.holds heap' (r 3) ((q 0, 8) :: rest)
              (Function.update f (keyAt m (r 1) 32) (some w)) (n + 1))

variable {G : Program} {S : Given} {A : Activation} {V : PlaceView} {sp : Word}
  {depth k n : Nat} {w l new ms ks : List (Word × Nat)} {m m' : Memory} {r : Nat → Word}
  {post : State → Prop} {f : List (BitVec 8) → Option Word} {b : List (BitVec 8)}
  {g : Flags} {fs : Word}

/-- `mapaccess2` looks for a key. The key is an input or lies in a range that the caller
knows. -/
theorem leads_placeHas (lib : PlaceLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l (ms ++ ks) m) (map : V.holds m (r 3) ms f n)
    (type : r 0 = placeMapType) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 1, 32)] l)
    (shown : Shown (reads G.p) 1 (r 1, 32)) (key : keyAt m' (r 1) 32 = b)
    (far : Away (sp + 8#64, 24) [(r 1, 32)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l (ms ++ ks) heap ∧ (∀ s ∈ ms ++ ks, Same s m heap) ∧
        Shown (reads G.p) 8 (q 0, 8) ∧ readLE heap (q 0) 8 = (f b).getD 0#64 ∧
        (q 3).setWidth 8 = (if (f b).isSome then 1#8 else 0#8) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x410de0#64, r, g, m', fs⟩ post := by
  subst top key
  have ready := ready_pool now pool.split.1 stores link high clear forward low_zero high_zero rfl
    thread sub use own deep (Nat.zero_le k) ⟨by simpa using far, trivial⟩
  exact leads_keep now pool (lib.has S r g m' fs ms f n type
    (lib.same map (pool.split.1.same inner stores)) ready shown) stores rfl
    sub use inner (Nat.zero_le k) next

/-- `mapassign` returns the place for the value of a key. The place and the other ranges `rest`
of the map replace the ranges `ms`. The key lies in one of the ranges `ks`. -/
theorem leads_placeAssign (lib : PlaceLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l ms m) (other : Pool G.base S A sp l ks m)
    (apart : ∀ s ∈ ms, Away s ks)
    (map : V.holds m (r 3) ms f n) (type : r 0 = placeMapType) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : (r 1, 32) ∈ ks)
    (cheap : V.total n ≤ k) (shown : Shown (reads G.p) 1 (r 1, 32)) (key : keyAt m (r 1) 32 = b)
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
    Leads G.p G.lib ⟨0x4110e0#64, r, g, m', fs⟩ post := by
  subst top
  replace key := (key_same (other.same inner stores _ own)).trans key
  subst key
  have ready := ready_pool now (qs := []) ((other.sub fun s mem =>
    List.mem_singleton.mp mem ▸ own).join pool) stores link high clear forward low_zero high_zero
    rfl thread sub use (fun _ mem => nomatch mem) deep cheap ⟨away_nil, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 24)]) now pool other apart
    (lib.assign S r g m' fs ms f n type (lib.same map (pool.same inner stores)) ready pool.able ?_
      shown) stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares out frozen => ?_
  · exact fun s mem => (apart s mem _ own).symm
  · obtain ⟨renew, other, bytes, rest, fresh, out⟩ := out
    exact next q g heap top same forward was after still spares
      ⟨other, bytes, rest, renew _ fresh, out⟩ frozen

end BtcLean.Impl.ISA.X86.Go
