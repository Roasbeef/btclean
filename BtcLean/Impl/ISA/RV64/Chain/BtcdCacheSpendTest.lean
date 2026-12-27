import BtcLean.Impl.ISA.BlockImages.BtcdCacheRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheAddAll

/-!
  # The coinbase test of the cache's `addTxIns` in btcd on RV64

  `addTxIns` spends nothing for a coinbase. The compiler has inlined the test.

  Checked claims:
  * `leads_cacheSpendTest`: the code finds out whether the transaction is a coinbase.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {hs new : List (Word × Nat)}
  {A : Activation} {depth k : Nat}

/-- The ranges that `addTxIns` writes and relies on, apart from the coins and the spent coins.
The caller has the stack pointer `x`, and the cache is at `v`. -/
abbrev cacheSpendAllHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551560#64, 56), (x + 8#64, 24), (v + 88#64, 8)]

/-- The state behind the test. The registers keep the cache, the btcutil.Tx and the header of the
spent coins, and X5 says whether the transaction is a coinbase. -/
private abbrev Tested (G : Program) (S : Given) (A : Activation) (x v b h : Word) (depth : Nat)
    (new hs : List (Word × Nat)) (k : Nat) (m : Memory) (tx : Tx) (t : State) : Prop :=
  t.pc = 0x2f099c#64 ∧ (t.regs 2 = x + 18446744073709551560#64 ∧ t.regs 27 = G.thread ∧
    t.regs 5 = (if tx.Coinbase then 1#64 else 0#64) ∧ t.regs 10 = v ∧ t.regs 11 = b ∧
    t.regs 12 = h) ∧
  Now G S A (x + 18446744073709551560#64) depth (cacheSpendAllHolds x v) (cacheSpendAllHolds x v)
    new k t.mem ∧
  Pool G S A (x + 18446744073709551560#64) (cacheSpendAllHolds x v) hs t.mem ∧
  (∀ s ∈ hs, Same s m t.mem) ∧ Same (x + 18446744073709551560#64, 8) m t.mem ∧
  Same (x + 8#64, 8) m t.mem ∧ Same (x + 24#64, 8) m t.mem ∧ Same (v + 88#64, 8) m t.mem

set_option maxRecDepth 65536 in
/-- The path of the test. -/
private theorem leads_cacheSpendPath {tx : Tx} {x v b h : Word}
    (lib : BlockLibrary G) (gl : Globals G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdCacheRV64.image m)
    (now : Now G S A (x + 18446744073709551560#64) depth (cacheSpendAllHolds x v)
      (cacheSpendAllHolds x v) new k m)
    (pool : Pool G S A (x + 18446744073709551560#64) (cacheSpendAllHolds x v) hs m)
    (deep : G.deep ≤ depth)
    (_ : Owned G.p.readable G.p.writable 8 (x + 18446744073709551560#64, 56))
    (args : Owned G.p.readable G.p.writable 8 (x + 8#64, 24)) (box : BoxAt G S b tx)
    (top : r 2 = x + 18446744073709551560#64) (thread : r 27 = G.thread) (at10 : r 10 = v)
    (at11 : r 11 = b) (at12 : r 12 = h) (saved : readLE m (x + 8#64) 8 = v)
    (saved' : readLE m (x + 24#64) 8 = h) (apart : Away (x + 8#64, 24) [(v + 88#64, 8)]) :
    Leads G.p G.lib ⟨0x2f093a#64, r, m⟩ (Tested G S A x v b h depth new hs k m tx) := by
  delta cacheSpendAllHolds at *
  have at_ := box.msg
  have shown := at_.shown
  have within := at_.own
  have shown' := box.shown
  have within' := box.own
  have still := now.world.still
  have skirts := now.skirts
  have len := at_.ins.len
  have lt := at_.ins.small
  have rows := at_.inputs
  simp only [BitVec.add_assoc, addLiterals] at len
  have tell := coinbase_slots tx
  generalize slots tx = xs at *
  have single : BitVec.ofNat 64 xs.length + 18446744073709551615#64 = 0#64 ↔ xs.length = 1 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  go_run
  refine leads_branch (fun one => ?_) fun more => ?_
  · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (single.mp one)
    obtain ⟨shown', inside, one, rest⟩ := rows
    have vout := one.index
    have size : y.input.prevout.txid.bytes.length = 32 := y.input.prevout.txid.2
    have shownx := one.shown
    have ownx := one.own
    have mask : 18446744073709551615#64 >>> 32 = 4294967295#64 := by decide
    go_run
    rw [mask]
    refine leads_branch (fun last => ?_) fun other => ?_
    · go_run
      go_keep pool lib.texts y.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
      · rw [size]
      · exact one.hash
      · exact gl.zeroHash
      · rw [size, List.length_replicate]
      have stored : Changes [(x + 16#64, 8)] m (Btcd.RiscV.storeLE 8 m (x + 16#64) b) := by
        region
      have frame' : Same (x + 18446744073709551560#64, 8) m heap := by
        refine same_trans (same_off stored (away_cons (by region) away_nil)) fun z hit => ?_
        exact spares _ List.mem_cons_self z
          ((show Part (x + 18446744073709551560#64, 8) (x + 18446744073709551560#64, 56) by
            region) z hit) (outside_iff.mpr fun _ mem => nomatch mem)
      have cache' : Same (x + 8#64, 8) m heap := by
        refine same_trans (same_off stored (away_cons (by region) away_nil)) fun z hit => ?_
        exact spares (x + 8#64, 24) (by simp) z
          ((show Part (x + 8#64, 8) (x + 8#64, 24) by region) z hit)
          (outside_iff.mpr fun _ mem => nomatch mem)
      have header' : Same (x + 24#64, 8) m heap := by
        refine same_trans (same_off stored (away_cons (by region) away_nil)) fun z hit => ?_
        exact spares (x + 8#64, 24) (by simp) z
          ((show Part (x + 24#64, 8) (x + 8#64, 24) by region) z hit)
          (outside_iff.mpr fun _ mem => nomatch mem)
      have count' : Same (v + 88#64, 8) m heap := by
        refine same_trans (same_off stored (away_cons ?_ away_nil)) fun z hit => ?_
        · exact Apart.symm (apart_parts (apart _ List.mem_cons_self)
            (show Part (x + 16#64, 8) (x + 8#64, 24) by region) .refl)
        exact spares (v + 88#64, 8) (by simp) z hit (outside_iff.mpr fun _ mem => nomatch mem)
      by_cases zero : y.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        go_run 0x8c
        refine .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], by
          rw [ite_eq_left (tell.mpr ⟨y, rfl, (null_parts _).mpr ⟨last, zero⟩⟩)]
          simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut],
          by simp only [↓readPut]⟩, now, pool, bytes, frame', cache', header', count'⟩
      · rw [ite_eq_right zero] at eq
        go_run 0x8c
        refine .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], ?_,
          by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut]⟩, now,
          pool, bytes, frame', cache', header', count'⟩
        rw [ite_eq_right]
        · simp only [↓readPut]
        · rw [tell]
          rintro ⟨z, eq', null⟩
          cases eq'
          exact zero ((null_parts _).mp null).2
    · go_run 0x8c
      refine .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], ?_,
        by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut]⟩, now, pool,
        fun _ _ _ _ => rfl, same_refl, same_refl, same_refl, same_refl⟩
      rw [ite_eq_right]
      · simp only [↓readPut]
      · rw [tell]
        simp [null_parts, other]
  · go_run 0x8c
    refine .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], ?_,
      by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut]⟩, now, pool,
      fun _ _ _ _ => rfl, same_refl, same_refl, same_refl, same_refl⟩
    rw [ite_eq_right]
    · simp only [↓readPut]
    · rw [tell]
      rintro ⟨z, rfl, -⟩
      exact more (single.mpr rfl)

/-- The test for a coinbase in the cache's `addTxIns`. Its result is in X5. The cache, the
btcutil.Tx and the header of the spent coins stay in X10, X11 and X12. -/
theorem leads_cacheSpendTest {tx : Tx} {x v b h : Word} {post : State → Prop}
    (lib : BlockLibrary G) (gl : Globals G S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdCacheRV64.image m)
    (now : Now G S A (x + 18446744073709551560#64) depth (cacheSpendAllHolds x v)
      (cacheSpendAllHolds x v) new k m)
    (pool : Pool G S A (x + 18446744073709551560#64) (cacheSpendAllHolds x v) hs m)
    (deep : G.deep ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (x + 18446744073709551560#64, 56))
    (args : Owned G.p.readable G.p.writable 8 (x + 8#64, 24)) (box : BoxAt G S b tx)
    (top : r 2 = x + 18446744073709551560#64) (thread : r 27 = G.thread) (at10 : r 10 = v)
    (at11 : r 11 = b) (at12 : r 12 = h) (saved : readLE m (x + 8#64) 8 = v)
    (saved' : readLE m (x + 24#64) 8 = h) (apart : Away (x + 8#64, 24) [(v + 88#64, 8)])
    (next : ∀ q heap, q 2 = x + 18446744073709551560#64 → q 27 = G.thread →
      q 5 = (if tx.Coinbase then 1#64 else 0#64) → q 10 = v → q 11 = b → q 12 = h →
      Now G S A (x + 18446744073709551560#64) depth (cacheSpendAllHolds x v)
        (cacheSpendAllHolds x v) new k heap →
      Pool G S A (x + 18446744073709551560#64) (cacheSpendAllHolds x v) hs heap →
      (∀ s ∈ hs, Same s m heap) → Same (x + 18446744073709551560#64, 8) m heap →
      Same (x + 8#64, 8) m heap → Same (x + 24#64, 8) m heap → Same (v + 88#64, 8) m heap →
      Frozen G.p m heap → Leads G.p G.lib ⟨0x2f099c#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f093a#64, r, m⟩ post := by
  refine ((leads_cacheSpendPath lib gl jumps code now pool deep frame args box top thread at10
    at11 at12 saved saved' apart).frozen G.keep).bind fun t both => ?_
  obtain ⟨⟨at_, ⟨one, two, three, four, five, six⟩, now, pool, bytes, a, b', c, d⟩, frozen⟩ := both
  obtain ⟨_, q, heap⟩ := t
  subst at_
  exact next q heap one two three four five six now pool bytes a b' c d frozen

end BtcLean.Impl.ISA.RV64.Chain
