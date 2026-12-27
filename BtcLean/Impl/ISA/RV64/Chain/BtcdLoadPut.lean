import BtcLean.Impl.ISA.RV64.Chain.CoinRuntime
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinLink

/-!
  # Storing a loaded coin in a view of btcd on RV64

  Checked claims:
  * `leads_loadPut`: `fetchUtxosFromCache` stores the pointer to the copy of an entry, or a nil
    pointer, for the outpoint.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {r u : Nat → Word}
  {m heap : Memory} {n : Nat} {p d x v z y : Word} {hs hs₀ ks vs new : List (Word × Nat)}
  {depth k : Nat} {t : CoinTable} {os : List OutPoint}

/-- What `fetchUtxosFromCache` writes besides the coins. -/
abbrev loadWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551536#64, 80), (x + 8#64, 40)]

/-- What it relies on. -/
abbrev loadHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551536#64, 80), (x + 8#64, 40), (v, 8)]

/-- What the function keeps on its stack. The outpoints are at `z`. -/
structure LoadKept (u : Nat → Word) (v z : Word) (len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551536#64) 8 = u 1
  /-- The number of entries. -/
  count : readLE m (u 2 + 18446744073709551584#64) 8 = BitVec.ofNat 64 len
  /-- The view. -/
  view : readLE m (u 2 + 8#64) 8 = v
  /-- The outpoints. -/
  list : readLE m (u 2 + 24#64) 8 = z
  /-- Their number. -/
  total : readLE m (u 2 + 32#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m v 8 = p

/-- The state between two entries. The ranges `ks` do not change. -/
structure LoadState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (hs₀ hs ks : List (Word × Nat))
    (n : Nat) (t : CoinTable) (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551536#64) depth (loadWrites x) (loadHolds x v) new k heap
  /-- The function owns the coins. -/
  pool : Pool G S A (x + 18446744073709551536#64) (loadHolds x v) hs heap
  /-- It owns other ranges. -/
  other : Pool G S A (x + 18446744073709551536#64) (loadHolds x v) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s ks
  /-- The coins. -/
  coins : CoinsIn G S V heap p hs t n
  /-- All ranges are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G A.mem heap hs₀ s
  /-- The other ranges have not changed. -/
  same : ∀ s ∈ ks, Same s A.mem heap

set_option maxRecDepth 65536 in
/-- The function stores the pointer `y` for the outpoint with the number `i`. -/
theorem leads_loadPut {i : Nat} {e : Option CoinEntry} {post : State → Prop}
    (lib : CoinRuntime G V) (list : OutPointsAt G S z os) (lt : i < os.length)
    (state : LoadState G S V A (u 2) v depth new k p hs₀ hs ks n t m)
    (kept : LoadKept u v z os.length p m) (entry : EntryIn G S m y vs e)
    (mine : Pool G S A (u 2 + 18446744073709551536#64) (loadHolds (u 2) v) vs m)
    (apart : ∀ s ∈ vs, Away s (hs ++ ks)) (made : ∀ s ∈ vs, Fresh G A.mem m [] s)
    (deep : G.deep ≤ depth)
    (cheap : V.total n ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551536#64, 80))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40)) (view : Shown G.p.readable 8 (v, 8))
    (away : Away (u 2 + 18446744073709551536#64, 80) [(u 2 + 8#64, 40), (v, 8)])
    (top : r 2 = u 2 + 18446744073709551536#64) (thread : r 27 = G.thread)
    (at5 : r 5 = BitVec.ofNat 64 i) (at6 : r 6 = y)
    (slot : readLE m (u 2 + 18446744073709551576#64) 8 = BitVec.ofNat 64 i)
    (place : readLE m (u 2 + 18446744073709551608#64) 8 = d)
    (next : ∀ q heap hs' new,
      LoadState G S V A (u 2) v depth new (k - V.total n) p hs₀ hs' ks (n + 1)
        (Function.update t os[i] (some e)) heap →
      LoadKept u v z os.length p heap → q 2 = u 2 + 18446744073709551536#64 → q 27 = G.thread →
      q 5 = BitVec.ofNat 64 (i + 1) → q 10 = d + 8#64 → q 11 = BitVec.ofNat 64 os.length →
      Leads G.p G.lib ⟨0x2f2efa#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f2f6a#64, r, m⟩ post := by
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, other, far, coins,
    fresh, same⟩ := state
  obtain ⟨back, count, saved, saved', total, map⟩ := kept
  have few := list.few
  delta loadWrites loadHolds at *
  have still := now.world.still
  have skirts := now.skirts
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [show z + BitVec.ofNat 64 i * 36#64 = z + BitVec.ofNat 64 (36 * i) by
    rw [Nat.mul_comm, BitVec.ofNat_mul]]
  have was := now.stores (m' := Btcd.RiscV.storeLE 8 m (u 2 + 18446744073709551592#64) y)
    (by region)
  obtain ⟨own, shown, key⟩ := list.at_ lt was.world.still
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
    (b := spendKey os[i]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_16 =>
    go_next q heap ⟨pool', bytes, rest, ⟨own', near', freshes⟩, apart', slot', nodes⟩
    obtain ⟨now, pools, spot⟩ := now.pick (own'.join pool') (.head _)
      (ks := rest ++ (es ++ (vs ++ ks))) (fun s mem => .tail _ mem) fun s mem =>
        (List.mem_append.mp mem).elim (apart' s) (near' _ (.head _) s)
    have stay := bytes
    clear own' pool' bytes
    have rt := lib.rt
    have barrier := rt.flag
    go_run
    go_meet_keep pools 0x2f2ee8 [6 ↦ y, 10] with q' last
    go_run 0x7a
    have store : Changes [(q 10, 8)] last (Btcd.RiscV.storeLE 8 last (q 10) y) := by region
    have kept := same_all bytes (pools.same (by region) store)
    have slots : LoadKept u v z os.length p (Btcd.RiscV.storeLE 8 last (q 10) y) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have value : readLE (Btcd.RiscV.storeLE 8 last (q 10) y) (q 10) 8 = y := by
      simp only [readMemory]
    obtain ⟨now, pools⟩ := now.commit pools (store.mono (by simp))
    obtain ⟨now, pools⟩ := now.unpick pools spot
    replace pools := pools.less (qs := [(u 2 + 18446744073709551536#64, 80), (u 2 + 8#64, 40),
      (v, 8)]) (by region)
    replace now := now.less (d := depth) (w' := [(u 2 + 18446744073709551536#64, 80),
      (u 2 + 8#64, 40)]) (l' := [(u 2 + 18446744073709551536#64, 80), (u 2 + 8#64, 40), (v, 8)])
      (n' := new) (by region) (by region) (fun s mem => ⟨s, mem, .refl⟩) le_rfl
      (Nat.le_refl (k - V.total n))
    have through (s : Word × Nat) (one : s ∈ es ++ (vs ++ ks)) :=
      same_trans (stay s one) (kept s (List.mem_append_right _ one))
    generalize Btcd.RiscV.storeLE 8 last (q 10) y = final at *
    refine next _ final (((q 10, 8) :: rest) ++ (vs ++ es)) new ⟨⟨jumps, reads, sigs, scripts,
      merkle, sizes, sanity, code⟩, now, pools.sub fun s one => ?_, pools.sub fun s one => ?_,
      fun s one => ?_, ⟨_, _, _, rfl, coins.link (fun s one => through s ?_) (nodes final y
        (fun s one => kept s (List.mem_append_left _ one)) value) (entry.same fun s one =>
          through s ?_) (fun s one t two => apart s one t ?_) fun s one => ?_⟩, fun s one => ?_,
      fun s one => ?_⟩ slots ?_ ?_ ?_ ?_ ?_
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
    · have held : Held G (u 2 + 18446744073709551536#64) final s := pools.held s (by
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
    · simp only [↓readPut]
    · simp only [↓readPut]
      exact (BitVec.ofNat_add i 1).symm
    · simp only [↓readPut]
    · simp only [↓readPut]
  case refine_1 =>
    refine lib.maps.same coins.map (pool.split.1.same
      (w := [(u 2 + 18446744073709551536#64, 80)]) ?_ ?_) <;> go_side
  case refine_14 => exact key
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
