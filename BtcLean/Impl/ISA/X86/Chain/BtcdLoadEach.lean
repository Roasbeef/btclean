import BtcLean.Impl.ISA.X86.Chain.BtcdLoadCopy

/-!
  # The loop over the loaded coins in btcd on x86-64

  Checked claims:
  * `leads_loadEach`: `fetchUtxosFromCache` stores a copy of each entry in the view.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation CoinEntryAt CoinMapView EntriesAt EntryIn Fresh Given
  OutPointsAt Pool same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {u : Nat → Word}
  {start : Memory} {N : Nat} {p d v z : Word} {hs₀ ks ws : List (Word × Nat)}
  {depth k cost cost' D : Nat} {os : List OutPoint} {es : List (Option CoinEntry)} {fs : Word}

/-- The program writes to its frame. -/
theorem LoadState.stores {x : Word} {t : CoinTable} {n : Nat} {m heap : Memory}
    {hs new : List (Word × Nat)} (h : LoadState G S V A x v depth new k p hs₀ hs ks n t m)
    (lib : CoinRuntime G V) (code : CoinCode G heap)
    (stores : Changes [(x + 18446744073709551528#64, 88)] m heap) :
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
    (lib : CoinRuntime G V) (gl : CoinInputs G S) (list : OutPointsAt G.base S z os)
    (ready : Ready G S u start [(u 4 + 8#64, 40)] [(v, 8)] D cost) (big : 88 ≤ D)
    (rows : EntriesAt G.base S start d ks es) (same_ : es.length = os.length)
    (deep : G.deep ≤ depth)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40)) (view : Shown (reads G.p) 8 (v, 8))
    (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (hs new : List (Word × Nat))
      (t : CoinTable) (n : Nat), i + j = os.length → n + j ≤ N →
    LoadState G S V ⟨u 4, ws, cost', start⟩ (u 4) v depth new (k + j * (G.fee + V.total N)) p hs₀
      hs ks n t heap →
    Midway G 80 u start q heap → LoadKept u v z d os.length p heap →
    q 1 = BitVec.ofNat 64 i → q 0 = d → q 3 = BitVec.ofNat 64 os.length →
    (∀ q g heap hs new,
      LoadState G S V ⟨u 4, ws, cost', start⟩ (u 4) v depth new k p hs₀ hs ks (n + j)
        (t.load ((os.zip es).drop i)) heap →
      Midway G 80 u start q heap → LoadKept u v z d os.length p heap →
      Leads G.p G.lib ⟨0x7c7dfe#64, q, g, heap, fs⟩ post) →
    Leads G.p G.lib ⟨0x7d28a0#64, q, g, heap, fs⟩ post := by
  have few := list.few
  induction j with
  | zero =>
    intro i q g heap hs new t n eq le state mid kept at1 at0 at3 done
    obtain rfl : i = os.length := by omega
    have code := state.code.coins
    have from_ := mid
    obtain ⟨top, base, thread, low, high, forward, back, saved⟩ := mid
    xgo_run
    rw [ite_eq_left le_rfl]
    refine done _ _ _ hs new ?_ from_ kept
    rw [List.drop_eq_nil_of_le (by simp)]
    simpa [CoinTable.load] using state
  | succ j ih =>
    intro i q g heap hs new t n eq le state mid kept at1 at0 at3 done
    have lt : i < os.length := by omega
    have lt' : i < es.length := by omega
    have rows' := rows.same state.same
    have entry := rows'.entries i lt'
    have mem := rows.mem i lt'
    have near : (BitVec.ofNat 64 (8 * i) - 0).toNat + 8 ≤ 8 * es.length := by
      simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
      omega
    have shown : Shown (reads G.p) 8 (d + BitVec.ofNat 64 (8 * i), 8) :=
      ⟨by have := rows.shown.1; bv_omega, span_of .add .base near rows.shown.read⟩
    have own : Within S.I (d + BitVec.ofNat 64 (8 * i), 8) :=
      rows.own.part (part_of .add .base near)
    have was := state
    obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, other, far,
      coins, fresh, same⟩ := state
    obtain ⟨count, saved₁, saved₂, saved₃, total, map⟩ := kept
    delta loadWrites loadHolds at *
    have still := now.world.still
    have skirts := now.skirts
    have ready' := ready
    xgo_resume 80
    xgo_run 137
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 146
    simp only [index_eight]
    xgo_run 152
    refine leads_name (fun h' => CoinCode G h' ∧
      Changes [(u 4 + 18446744073709551528#64, 88)] heap h' ∧ LoadKept u v z d os.length p h' ∧
      readLE h' (u 4 + 18446744073709551568#64) 8 = BitVec.ofNat 64 i ∧
      readLE h' (u 4) 8 = readLE start (u 4) 8 ∧
      readLE h' (u 4 + 18446744073709551608#64) 8 = u 5)
      ⟨⟨sigs, scripts, merkle, sizes, code⟩, by region,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ ?onward
    case onward =>
      clear sigs scripts merkle sizes code
      intro h' ⟨code, stores, kept, slot, back, saved⟩
      replace was := was.stores lib code stores
      have entry' := (rows.same was.same).entries i lt'
      have few_ : V.total n ≤ V.total N := lib.maps.mono (by omega)
      have at_ : (os.zip es).drop i = (os[i], es[i]) :: (os.zip es).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      have go (K : Nat) (enough : V.total n + (k + j * (G.fee + V.total N)) ≤ K) (y : Word)
          (vs : List (Word × Nat)) (r : Nat → Word) (g : Flags) (m : Memory)
          (new : List (Word × Nat))
          (state : LoadState G S V ⟨u 4, ws, cost', start⟩ (u 4) v depth new K p hs₀ hs ks n t m)
          (mid : Midway G 80 u start r m)
          (kept : LoadKept u v z d os.length p m) (entry : EntryIn G.base S m y vs es[i])
          (mine : Pool G.base S ⟨u 4, ws, cost', start⟩ (u 4 + 18446744073709551528#64)
            (loadHolds (u 4) v) vs m)
          (apart : ∀ s ∈ vs, Away s (hs ++ ks)) (made : ∀ s ∈ vs, Fresh G.base start m [] s)
          (at1 : r 1 = BitVec.ofNat 64 i) (at2 : r 2 = y)
          (slot : readLE m (u 4 + 18446744073709551568#64) 8 = BitVec.ofNat 64 i) :
          Leads G.p G.lib ⟨0x7c7d9f#64, r, g, m, fs⟩ post := by
        refine leads_loadPut lib list lt ready' big mid state kept entry mine apart made deep
          (by omega) args view at1 at2 slot ?_
        intro q g heap hs' new state mid kept at1 at0 at3
        refine ih (i + 1) q g heap hs' new _ (n + 1) (by omega) (by omega)
          (state.cheaper (by omega)) mid kept at1 at0 at3 ?_
        intro q g heap hs' new state
        rw [at_] at done
        rw [show n + 1 + j = n + (j + 1) by omega] at state
        exact done q g heap hs' new state
      cases one : es[i] with
      | none =>
        rw [one] at entry' go
        replace entry' : readLE S.start (d + BitVec.ofNat 64 (8 * i)) 8 = 0#64 := entry'
        obtain ⟨sigs, scripts, merkle, sizes, code⟩ := code
        rw [entry', ite_eq_left rfl]
        xgo_run 255
        refine go _ (by rw [Nat.succ_mul]; omega) 0#64 [] _ _ h' new was ?mid kept ⟨rfl, rfl⟩ .nil
          (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) ?_ ?_ slot
        case mid => xgo_midway
        all_goals simp only [↓readPut]
      | some e =>
        rw [one] at entry' mem go
        have mem := mem rfl
        change CoinEntryAt G.base S h' (readLE S.start (d + BitVec.ofNat 64 (8 * i)) 8) e at entry'
        rw [ite_eq_right entry'.some]
        refine leads_loadCopy lib gl ready' big (by xgo_midway) was kept entry' mem deep
          (by rw [Nat.succ_mul]; omega) ?_ slot ?_
        · simp only [↓readPut]
        intro q g heap new y state mid kept entry mine apart made at1 at2 slot
        exact go _ (by rw [Nat.succ_mul]; omega) y [(y, 40)] q g heap new state mid kept
          ⟨entry, rfl⟩ mine (fun s mem => List.mem_singleton.mp mem ▸ apart)
          (fun s mem => List.mem_singleton.mp mem ▸ made) at1 at2 slot
    all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
