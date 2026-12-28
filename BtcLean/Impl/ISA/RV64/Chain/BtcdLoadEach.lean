import BtcLean.Impl.ISA.RV64.Chain.BtcdLoadCopy

/-!
  # The loop over the loaded coins in btcd on RV64

  Checked claims:
  * `leads_loadEach`: `fetchUtxosFromCache` stores a copy of each entry in the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {u : Nat → Word}
  {p d v z : Word} {hs₀ ks : List (Word × Nat)} {depth k N : Nat} {os : List OutPoint}
  {es : List (Option CoinEntry)}

/-- The program writes to its frame. -/
theorem LoadState.stores {x : Word} {t : CoinTable} {n : Nat} {m heap : Memory}
    {hs new : List (Word × Nat)} (h : LoadState G S V A x v depth new k p hs₀ hs ks n t m)
    (lib : CoinRuntime G V) (code : CoinCode G.p heap)
    (stores : Changes [(x + 18446744073709551536#64, 80)] m heap) :
    LoadState G S V A x v depth new k p hs₀ hs ks n t heap := by
  have one := h.pool.same (by region) stores
  have two := h.other.same (by region) stores
  obtain ⟨now, pool⟩ := h.now.commit h.pool (stores.mono (by simp))
  have other := (h.now.commit h.other (stores.mono (by simp))).2
  exact ⟨code, now, pool, other, h.far, h.coins.same lib.maps one,
    fun s mem => (h.fresh s mem).last (pool.held s mem),
    fun s mem => same_trans (h.same s mem) (two s mem)⟩

/-- The function may use less from now on. -/
theorem LoadState.cheaper {x : Word} {t : CoinTable} {n k' : Nat} {heap : Memory}
    {hs new : List (Word × Nat)} (h : LoadState G S V A x v depth new k p hs₀ hs ks n t heap)
    (le : k' ≤ k) : LoadState G S V A x v depth new k' p hs₀ hs ks n t heap :=
  { h with now := h.now.cheaper le }

set_option maxRecDepth 65536 in
/-- The loop stores the entries from the number `i` on. The pointers to them start at `d`, and the
outpoints at `z`. -/
theorem leads_loadEach {post : State → Prop}
    (lib : CoinRuntime G V) (gl : CoinInputs G S) (list : OutPointsAt G S z os)
    (rows : EntriesAt G S A.mem d ks es) (same_ : es.length = os.length) (deep : G.deep ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551536#64, 80))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40)) (view : Shown G.p.readable 8 (v, 8))
    (away : Away (u 2 + 18446744073709551536#64, 80) [(u 2 + 8#64, 40), (v, 8)])
    (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (heap : Memory) (hs new : List (Word × Nat)) (t : CoinTable)
      (n : Nat), i + j = os.length → n + j ≤ N →
    LoadState G S V A (u 2) v depth new (k + j * (G.fee + V.total N)) p hs₀ hs ks n t heap →
    LoadKept u v z os.length p heap →
    q 2 = u 2 + 18446744073709551536#64 → q 27 = G.thread → q 5 = BitVec.ofNat 64 i →
    q 10 = d + BitVec.ofNat 64 (8 * i) → q 11 = BitVec.ofNat 64 os.length →
    (∀ q heap hs new,
      LoadState G S V A (u 2) v depth new k p hs₀ hs ks (n + j) (t.load ((os.zip es).drop i))
        heap → LoadKept u v z os.length p heap → q 2 = u 2 + 18446744073709551536#64 →
      q 27 = G.thread → Leads G.p G.lib ⟨0x2f881e#64, q, heap⟩ post) →
    Leads G.p G.lib ⟨0x2f875a#64, q, heap⟩ post := by
  have few := list.few
  induction j with
  | zero =>
    intro i q heap hs new t n eq le state kept top thread at5 at10 at11 done
    obtain rfl : i = os.length := by omega
    have code := state.code.coins
    go_run
    rw [ite_eq_left le_rfl]
    refine done _ _ hs new ?_ kept top thread
    rw [List.drop_eq_nil_of_le (by simp)]
    simpa [CoinTable.load] using state
  | succ j ih =>
    intro i q heap hs new t n eq le state kept top thread at5 at10 at11 done
    have lt : i < os.length := by omega
    have lt' : i < es.length := by omega
    have rows' := rows.same state.same
    have entry := rows'.entries i lt'
    have mem := rows.mem i lt'
    have near : (BitVec.ofNat 64 (8 * i) - 0).toNat + 8 ≤ 8 * es.length := by
      simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
      omega
    have shown : Shown G.p.readable 8 (d + BitVec.ofNat 64 (8 * i), 8) :=
      ⟨by have := rows.shown.1; bv_omega, span_of .add .base near rows.shown.read⟩
    have own : Within S.I (d + BitVec.ofNat 64 (8 * i), 8) :=
      rows.own.part (part_of .add .base near)
    have was := state
    obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, other, far,
      coins, fresh, same⟩ := state
    obtain ⟨back, count, saved, saved', total, map⟩ := kept
    delta loadWrites loadHolds at *
    have still := now.world.still
    have skirts := now.skirts
    generalize at_a : d + BitVec.ofNat 64 (8 * i) = a at *
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run
    refine leads_name (fun h' => CoinCode G.p h' ∧
      Changes [(u 2 + 18446744073709551536#64, 80)] heap h' ∧ LoadKept u v z os.length p h' ∧
      readLE h' (u 2 + 18446744073709551576#64) 8 = BitVec.ofNat 64 i ∧
      readLE h' (u 2 + 18446744073709551608#64) 8 = a)
      ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, by region,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ ?_
    case refine_9 =>
      clear jumps reads sigs scripts merkle sizes sanity code
      intro h' ⟨code, stores, kept, slot, place⟩
      have entry' := (rows.same (was.stores lib code stores).same).entries i lt'
      replace was := was.stores lib code stores
      simp only [at_a] at entry' mem
      have few_ : V.total n ≤ V.total N := lib.maps.mono (by omega)
      have at_ : (os.zip es).drop i = (os[i], es[i]) :: (os.zip es).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      have go (K : Nat) (big : V.total n + (k + j * (G.fee + V.total N)) ≤ K) (y : Word)
          (vs : List (Word × Nat)) (r : Nat → Word) (m : Memory) (new : List (Word × Nat))
          (state : LoadState G S V A (u 2) v depth new K p hs₀ hs ks n t m)
          (kept : LoadKept u v z os.length p m) (entry : EntryIn G S m y vs es[i])
          (mine : Pool G S A (u 2 + 18446744073709551536#64) (loadHolds (u 2) v) vs m)
          (apart : ∀ s ∈ vs, Away s (hs ++ ks)) (made : ∀ s ∈ vs, Fresh G A.mem m [] s)
          (top : r 2 = u 2 + 18446744073709551536#64) (thread : r 27 = G.thread)
          (at5 : r 5 = BitVec.ofNat 64 i) (at6 : r 6 = y)
          (slot : readLE m (u 2 + 18446744073709551576#64) 8 = BitVec.ofNat 64 i)
          (place : readLE m (u 2 + 18446744073709551608#64) 8 = a) :
          Leads G.p G.lib ⟨0x2f87ca#64, r, m⟩ post := by
        refine leads_loadPut lib list lt state kept entry mine apart made deep (by omega) frame args
          view away top thread at5 at6 slot place ?_
        intro q heap hs' new state kept top thread at5 at10 at11
        refine ih (i + 1) q heap hs' new _ (n + 1) (by omega) (by omega)
          (state.cheaper (by omega)) kept top thread at5 ?_ at11 ?_
        · rw [at10, ← at_a, BitVec.add_assoc, show 8 * (i + 1) = 8 * i + 8 by omega,
            BitVec.ofNat_add]
        · intro q heap hs' new state
          rw [at_] at done
          rw [show n + 1 + j = n + (j + 1) by omega] at state
          exact done q heap hs' new state
      cases one : es[i] with
      | none =>
        rw [one] at entry' go
        replace entry' : readLE S.start a 8 = 0#64 := entry'
        obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
        rw [entry', ite_eq_left rfl]
        go_run 0xea
        exact go _ (by rw [Nat.succ_mul]; omega) 0#64 [] _ h' new was kept ⟨rfl, rfl⟩ .nil
          (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) (by simp only [↓readPut])
          (by simp only [↓readPut]) (by simp only [↓readPut])
          (by simp only [↓readPut]) slot place
      | some e =>
        rw [one] at entry' mem go
        have mem := mem rfl
        change CoinEntryAt G S h' (readLE S.start a 8) e at entry'
        rw [ite_eq_right entry'.some]
        refine leads_loadCopy lib gl was kept entry' mem deep (by rw [Nat.succ_mul]; omega) frame
          away (by simp only [↓readPut]) (by simp only [↓readPut])
          (by simp only [↓readPut]) slot place ?_
        intro q heap new y state kept entry mine apart made top thread at5 at6 slot place
        exact go _ (by rw [Nat.succ_mul]; omega) y [(y, 40)] q heap new state kept ⟨entry, rfl⟩
          mine (fun s mem => List.mem_singleton.mp mem ▸ apart)
          (fun s mem => List.mem_singleton.mp mem ▸ made) top thread at5 at6 slot place
    all_goals simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
