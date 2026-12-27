import BtcLean.Impl.ISA.RV64.Chain.Go.CoinLink
import BtcLean.Impl.ISA.X86.Chain.CoinRuntime
import BtcLean.Impl.ISA.X86.Chain.Go.CoinCache
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled
import BtcLean.Impl.ISA.X86.Chain.Go.Then

/-!
  # Storing a loaded coin in a view of btcd on x86-64

  Checked claims:
  * `leads_loadPut`: `fetchUtxosFromCache` stores the pointer to the copy of an entry, or a nil
    pointer, for the outpoint.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation CoinMapView CoinsIn EntryIn Fresh Given Held Now
  OutPointsAt Pool same_all same_trans spendKey)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r u : Nat → Word}
  {m heap start : Memory} {n : Nat} {p d v z y : Word} {hs hs₀ ks vs new ws : List (Word × Nat)}
  {depth k cost cost' D : Nat} {t : CoinTable} {os : List OutPoint} {g : Flags} {fs : Word}

/-- What `fetchUtxosFromCache` writes besides the coins. -/
abbrev loadWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551528#64, 88), (x + 8#64, 40)]

/-- What it relies on. -/
abbrev loadHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551528#64, 88), (x + 8#64, 40), (x, 8), (v, 8)]

/-- What the function keeps on its stack. The pointers to the entries start at `d`, and the
outpoints are at `z`. -/
structure LoadKept (u : Nat → Word) (v z d : Word) (len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The number of entries. -/
  count : readLE m (u 4 + 18446744073709551576#64) 8 = BitVec.ofNat 64 len
  /-- The entries. -/
  rows : readLE m (u 4 + 18446744073709551600#64) 8 = d
  /-- The view. -/
  view : readLE m (u 4 + 8#64) 8 = v
  /-- The outpoints. -/
  list : readLE m (u 4 + 24#64) 8 = z
  /-- Their number. -/
  total : readLE m (u 4 + 32#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m v 8 = p

/-- The state between two entries. The ranges `ks` do not change. -/
structure LoadState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (hs₀ hs ks : List (Word × Nat))
    (n : Nat) (t : CoinTable) (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551528#64) depth (loadWrites x) (loadHolds x v) new k heap
  /-- The function owns the coins. -/
  pool : Pool G.base S A (x + 18446744073709551528#64) (loadHolds x v) hs heap
  /-- It owns other ranges. -/
  other : Pool G.base S A (x + 18446744073709551528#64) (loadHolds x v) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s ks
  /-- The coins. -/
  coins : CoinsIn G.base S V heap p hs t n
  /-- All ranges are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G.base A.mem heap hs₀ s
  /-- The other ranges have not changed. -/
  same : ∀ s ∈ ks, Same s A.mem heap

set_option maxRecDepth 65536 in
/-- The function stores the pointer `y` for the outpoint with the number `i`. -/
theorem leads_loadPut {i : Nat} {e : Option CoinEntry} {post : State → Prop}
    (lib : CoinRuntime G V) (list : OutPointsAt G.base S z os) (lt : i < os.length)
    (ready : Ready G S u start [(u 4 + 8#64, 40)] [(v, 8)] D cost) (big : 88 ≤ D)
    (mid : Midway G 80 u start r m)
    (state : LoadState G S V ⟨u 4, ws, cost', start⟩ (u 4) v depth new k p hs₀ hs ks n t m)
    (kept : LoadKept u v z d os.length p m) (entry : EntryIn G.base S m y vs e)
    (mine : Pool G.base S ⟨u 4, ws, cost', start⟩ (u 4 + 18446744073709551528#64)
      (loadHolds (u 4) v) vs m)
    (apart : ∀ s ∈ vs, Away s (hs ++ ks)) (made : ∀ s ∈ vs, Fresh G.base start m [] s)
    (deep : G.deep ≤ depth) (cheap : V.total n ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40)) (view : Shown (reads G.p) 8 (v, 8))
    (at1 : r 1 = BitVec.ofNat 64 i) (at2 : r 2 = y)
    (slot : readLE m (u 4 + 18446744073709551568#64) 8 = BitVec.ofNat 64 i)
    (next : ∀ q g heap hs' new,
      LoadState G S V ⟨u 4, ws, cost', start⟩ (u 4) v depth new (k - V.total n) p hs₀ hs' ks (n + 1)
        (Function.update t os[i] (some e)) heap → Midway G 80 u start q heap →
      LoadKept u v z d os.length p heap → q 1 = BitVec.ofNat 64 (i + 1) → q 0 = d →
      q 3 = BitVec.ofNat 64 os.length → Leads G.p G.lib ⟨0x7c08c0#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c093f#64, r, g, m, fs⟩ post := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, other, far, coins,
    fresh, same⟩ := state
  obtain ⟨count, rows, saved, saved', total, map⟩ := kept
  have few := list.few
  delta loadWrites loadHolds at *
  have ready' := ready
  have rt := lib.rt
  have barrier := rt.flag
  xgo_resume 80
  xgo_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  xgo_run 300
  simp only [index_outpoint]
  xgo_run
  have was := now.stores (m' := Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m
    (u 4 + 18446744073709551584#64) y) (u 4 + 18446744073709551528#64) 8128881#64) (by region)
  obtain ⟨own, shown, key⟩ := list.at_ lt was.world.still
  replace shown : Shown (reads G.p) 1 _ := shown
  generalize z + BitVec.ofNat 64 (36 * i) = b at *
  obtain ⟨ms, es, f, rfl, coins⟩ := coins
  have near (s : Word × Nat) (one : s ∈ ms) : Away s (es ++ (vs ++ ks)) := fun t two => by
    rcases List.mem_append.mp two with two | two
    · exact coins.far s one t two
    rcases List.mem_append.mp two with two | two
    · exact (apart t two s (List.mem_append_left _ (List.mem_append_left _ one))).symm
    · exact far s (List.mem_append_left _ one) t two
  refine leads_coinAssign lib.maps (now.input own) (pool.split.1.input own)
    ((pool.split.2.join (mine.join other)).input own) near (f := f) (n := n)
    (b := spendKey os[i]) ?root ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?key ?_ ?onward
  case onward =>
    xgo_next q heap ⟨pool', bytes, rest, ⟨own', near', freshes⟩, apart', slot', nodes⟩
    obtain ⟨now, pools, spot⟩ := now.pick (own'.join pool') (.head _)
      (ks := rest ++ (es ++ (vs ++ ks))) (fun s mem => .tail _ mem) fun s mem =>
        (List.mem_append.mp mem).elim (apart' s) (near' _ (.head _) s)
    have stay := bytes
    clear own' pool' bytes
    xgo_run
    xgo_meet_keep pools 0x7c08a9 [6 ↦ y, 0] with q' last
    xgo_run 128
    have store : Changes [(q 0, 8)] last (Btcd.RiscV.storeLE 8 last (q 0) y) := by region
    have kept := same_all bytes (pools.same (by region) store)
    have slots : LoadKept u v z d os.length p (Btcd.RiscV.storeLE 8 last (q 0) y) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have value : readLE (Btcd.RiscV.storeLE 8 last (q 0) y) (q 0) 8 = y := by
      simp only [readMemory]
    have back' : readLE (Btcd.RiscV.storeLE 8 last (q 0) y) (u 4) 8 = readLE start (u 4) 8 := by
      simp only [readMemory]
    have saved' : readLE (Btcd.RiscV.storeLE 8 last (q 0) y)
        (u 4 + 18446744073709551608#64) 8 = u 5 := by
      simp only [readMemory]
    obtain ⟨now, pools⟩ := now.commit pools (store.mono (by simp))
    obtain ⟨now, pools⟩ := now.unpick pools spot
    replace pools := pools.less (qs := [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 40),
      (u 4, 8), (v, 8)]) (by region)
    replace now := now.less (d := depth) (w' := [(u 4 + 18446744073709551528#64, 88),
      (u 4 + 8#64, 40)]) (l' := [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 40), (u 4, 8),
        (v, 8)]) (n' := new) (by region) (by region) (fun s mem => ⟨s, mem, .refl⟩) le_rfl
      (Nat.le_refl (k - V.total n))
    have through (s : Word × Nat) (one : s ∈ es ++ (vs ++ ks)) :=
      same_trans (stay s one) (kept s (List.mem_append_right _ one))
    generalize Btcd.RiscV.storeLE 8 last (q 0) y = final at *
    refine next _ _ final (((q 0, 8) :: rest) ++ (vs ++ es)) new ⟨⟨sigs, scripts,
      merkle, sizes, code⟩, now, pools.sub fun s one => ?_, pools.sub fun s one => ?_,
      fun s one => ?_, ⟨_, _, _, rfl, coins.link (fun s one => through s ?_) (nodes final y
        (fun s one => kept s (List.mem_append_left _ one)) value) (entry.same fun s one =>
          through s ?_) (fun s one t two => apart s one t ?_) fun s one => ?_⟩, fun s one => ?_,
      fun s one => ?_⟩ (by xgo_midway) slots ?_ ?_ ?_
    · simp only [List.mem_append, List.mem_cons] at one ⊢
      tauto
    · simp only [List.mem_append, List.mem_cons]
      tauto
    · simp only [List.cons_append, List.mem_append, List.mem_cons] at one
      rcases one with one | one | one | one
      · subst one
        exact fun t two => near' _ (.head _) t (List.mem_append_right _
          (List.mem_append_right _ two))
      · exact fun t two => near' s (.tail _ one) t (List.mem_append_right _
          (List.mem_append_right _ two))
      · exact fun t two => apart s one t (List.mem_append_right _ two)
      · exact far s (List.mem_append_right _ one)
    · exact List.mem_append_left _ one
    · exact List.mem_append_right _ (List.mem_append_left _ one)
    · exact List.mem_append_left _ (List.mem_append_right _ two)
    · exact fun t two => near' s one t (by
        simp only [List.mem_append] at two ⊢
        tauto)
    · have held : Held G.base (u 4 + 18446744073709551528#64) final s := pools.held s (by
        simp only [List.mem_append, List.mem_cons] at one ⊢
        tauto)
      simp only [List.mem_append] at one
      rcases one with one | one | one
      · exact ((freshes s one).last held).trace fun o two =>
          fresh o (List.mem_append_left _ two)
      · exact (Fresh.more (made s one) (by simp)).last held
      · exact (fresh s (List.mem_append_right _ one)).last held
    · exact same_trans (same s one) (through s (List.mem_append_right _
        (List.mem_append_right _ one)))
    · simp only [↓readPut]
      exact (BitVec.ofNat_add i 1).symm
    · simp only [↓readPut]
    · simp only [↓readPut]
  case root =>
    refine lib.maps.same coins.map (pool.split.1.same
      (w := [(u 4 + 18446744073709551528#64, 88)]) ?_ ?_) <;> xgo_side
  case key =>
    simp only [↓readPut]
    exact key
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
