import BtcLean.Impl.ISA.X86.Chain.BtcdNeedGrow
import BtcLean.Impl.ISA.X86.Chain.BtcdRepeatWrite

/-!
  # The outpoints of one transaction in btcd's checkBIP0030 on x86-64

  Checked claims:
  * `leads_repeatGrow`: `checkBIP0030` moves the slice to a new array if there is no room, and
    appends an outpoint.
  * `leads_repeatPush`: it appends the outpoint of one output.
  * `leads_repeatOuts`: it appends the outpoints of all outputs of a transaction.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Fresh Given Now keyAt keyAt_spend key_same same_trans
  spendKey)
open BtcLean.Impl.ISA.RV64.Chain (NeedAt creates_drop)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word}
  {n depth k room i j cost cost' D : ℕ} {p a c d v b : Word} {bs : List Word} {txs : List Tx}
  {tx : Tx} {hs hs₀ cs ks new ws : List (Word × Nat)} {t : CoinTable} {l : List OutPoint}
  {o : OutPoint} {q : Nat → Word} {heap m₀ start : Memory} {g : Flags} {fs : Word}

/-- The outpoint of the output with the number `j`. -/
abbrev outAt (tx : Tx) (j : Nat) : OutPoint := ⟨tx.txid, UInt32.ofNat j⟩

set_option maxRecDepth 65536 in
/-- The slice has no room, and it moves to a new array. The outpoint is in the frame. -/
theorem leads_repeatGrow {e : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (deep : G.deep ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 7, 8), (u 0 + 184#64, 8)] D cost)
    (big : 328 ≤ D) (mid : Midway G 320 u start q heap)
    (state : RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new (k + e) p bs
      txs hs₀ hs cs [(d, 36 * l.length)] n t m₀ heap)
    (kept : RepeatKept u p c heap) (body : RepeatBody (u 4) a txs.length i tx heap)
    (array : NeedAt G.base ⟨u 4, ws, cost', start⟩ d l.length l heap) (few : l.length + 1 < 2 ^ 24)
    (tmp : keyAt heap (u 4 + 18446744073709551364#64) 36 = spendKey o)
    (cheap : G.fee + 4 * (36 * (l.length + 1)) ≤ e)
    (at0 : q 0 = BitVec.ofNat 64 j)
    (at3 : q 3 = BitVec.ofNat 64 l.length) (at6 : q 6 = d)
    (at8 : q 8 = BitVec.ofNat 64 (l.length + 1))
    (next : ∀ q g heap d room,
      RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new k p bs txs hs₀ hs cs
        [(d, 36 * room)] n t m₀ heap →
      Midway G 320 u start q heap → RepeatKept u p c heap →
      RepeatBody (u 4) a txs.length i tx heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room (l ++ [o]) heap →
      RepeatRegs (u 4) d tx (l ++ [o]).length room (j + 1) q →
      Leads G.p G.lib ⟨0x7cbce0#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7cbcf6#64, q, g, heap, fs⟩ post := by
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, cache, other, far, off,
    coins, older, fresh⟩ := state
  obtain ⟨chain, view, map, cached⟩ := kept
  obtain ⟨index, size, list, outs, id⟩ := body
  delta repeatWrites repeatHolds at *
  have ready' := ready
  xgo_resume 320
  have fits := array.fits
  have small := array.small
  have own : Within S.I (0xa4fee0#64, 48) := gl.outPoint.own
  have size36 : readLE S.start 0xa4fee0#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  have shown : Shown (reads G.p) 4 (d, 36 * l.length) := array.cells.toShown
  have there : ∀ mid, Changes [(u 4 + 18446744073709551288#64, 328)] heap mid →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d l.length l mid := fun mid stores =>
    array.same (other.same (by region) stores _ (.head _))
      ((other.stores now.able (stores.mono (by simp))).held _ (.head _))
  obtain ⟨now, pools, spot⟩ := now.pick (s := (d, 36 * l.length)) (ks := hs ++ cs)
    (pool.join (cache.join other)) (by simp) (fun s mem => by
      simp only [List.mem_append] at mem ⊢; tauto) fun s mem =>
        (List.mem_append.mp mem).elim
          (fun mem => (far s mem _ (List.mem_append_right _ (.head _))).symm)
          fun mem => (off s mem _ (.head _)).symm
  have was := pools
  have able := now.able
  have living := fun mid (stores : Changes ((d, 36 * l.length) :: repeatWrites (u 4)) heap mid) =>
    (now.stores stores).live
  have beyond : ∀ (mid last : Memory) s,
      Changes ((d, 36 * l.length) :: repeatWrites (u 4)) heap mid →
      Fresh G.base mid last [] s →
      Away s ((d, 36 * l.length) :: repeatHolds (u 4) (u 7) (u 0)) := fun mid last s stores new =>
    (now.stores stores).away new (fun s mem => ⟨s, mem, .refl⟩) fun _ mem => nomatch mem
  xgo_run
  xgo_keep pools lib.msg.growSlice S _ _ _ _ 36 l.length 1 l.length 4 with v last
    ⟨room', enough, bound, len', cap', made, cells, copy⟩
  have made' := (made.chain (old' := []) (fun _ mem => nomatch mem) (living _ (by region))).last
    (now.held _ (.head _))
  replace pools := pools.cons_stores was able (by region) made
  replace cells : Owned (reads G.p) (writes G.p) 4 _ := cells
  have grown := bytes
  xgo_run 329
  have slots : RepeatKept u p c last := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  have parts : RepeatBody (u 4) a txs.length i tx last := by
    refine ⟨?_, ?_, ?_, ?_, id.same (Hash256.length_val _) (by region)⟩ <;>
      simp only [readMemory]
  have tmp' : keyAt last (u 4 + 18446744073709551364#64) 36 = spendKey o := by
    refine (key_same (?_ : Same (u 4 + 18446744073709551364#64, 36) heap last)).trans tmp
    region
  have spot' := beyond _ _ _ (by region) made
  have clear₁ := fun s mem => pools.away s mem _ (.head _)
  obtain ⟨now, pools⟩ := now.unpick pools spot'
  replace pools := pools.less (qs := repeatHolds (u 4) (u 7) (u 0)) fun s mem =>
    ⟨s, .tail _ mem, .refl⟩
  have now : Now G.base S ⟨u 4, ws, cost', start⟩ (u 4 + 18446744073709551288#64) depth
    (repeatWrites (u 4)) (repeatHolds (u 4) (u 7) (u 0)) _ k last := now.less
      (fun s mem => ⟨s, .tail _ mem, .refl⟩) (fun s mem => ⟨s, .tail _ mem, .refl⟩)
      (fun s mem => ⟨s, mem, .refl⟩) le_rfl (by omega)
  refine leads_repeatWrite (d := v 0) (room := room') (l := l) (o := o) (j := j) (p := p) (c := c)
    (a := a) (i := i) (tx := tx) lib ready' big (by xgo_midway)
    ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pools.sub fun s mem => ?_,
      pools.sub fun s mem => ?_, pools.sub fun s mem => ?_, fun s mem => ?_, fun s mem => ?_,
      coins.same lib.maps fun s mem => grown s (List.mem_append_left _ mem),
      fun s mem => same_trans (older s mem) (grown s (List.mem_append_right _ mem)),
      fun s mem => (fresh s mem).last (pools.held s (.tail _ (List.mem_append_left _ mem)))⟩
    slots parts ((there _ (by region)).moved copy (by omega) (by omega) cells made') (by omega)
    tmp' ?_ ?_ ?_ ?_ ?_ ?_ fun q g heap => next q g heap _ room'
  · exact .tail _ (List.mem_append_left _ mem)
  · exact .tail _ (List.mem_append_right _ mem)
  · exact List.mem_singleton.mp mem ▸ .head _
  · exact fun t one => (List.mem_append.mp one).elim
      (fun one => far s mem t (List.mem_append_left _ one))
      fun one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_left _ mem)
  · exact fun t one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_right _ mem)
  all_goals simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- It appends the outpoint of one output. -/
theorem leads_repeatPush {e : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (deep : G.deep ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 7, 8), (u 0 + 184#64, 8)] D cost)
    (big : 328 ≤ D) (mid : Midway G 320 u start q heap)
    (state : RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new (k + e) p bs
      txs hs₀ hs cs [(d, 36 * room)] n t m₀ heap)
    (kept : RepeatKept u p c heap) (body : RepeatBody (u 4) a txs.length i tx heap)
    (array : NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l heap) (few : l.length + 1 < 2 ^ 24)
    (lt : j < tx.body.outputs.val.length) (small : tx.body.outputs.val.length < 2 ^ 31)
    (cheap : G.fee + 4 * (36 * (l.length + 1)) ≤ e)
    (regs : RepeatRegs (u 4) d tx l.length room j q)
    (next : ∀ q g heap d room,
      RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new k p bs txs hs₀ hs cs
        [(d, 36 * room)] n t m₀ heap →
      Midway G 320 u start q heap → RepeatKept u p c heap →
      RepeatBody (u 4) a txs.length i tx heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room (l ++ [outAt tx j]) heap →
      RepeatRegs (u 4) d tx (l ++ [outAt tx j]).length room (j + 1) q →
      Leads G.p G.lib ⟨0x7cbce0#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7cbce0#64, q, g, heap, fs⟩ post := by
  have whole := state
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, cache, other, far, off,
    coins, older, fresh⟩ := state
  have kept' := kept
  obtain ⟨chain, view, map, cached⟩ := kept
  have body' := body
  obtain ⟨index, size, list, outs, id⟩ := body
  obtain ⟨at0, at1, at2, at3, at6, at7⟩ := regs
  delta repeatWrites repeatHolds at *
  have ready' := ready
  xgo_resume 320
  have fits := array.fits
  have short := array.small
  xgo_run 390
  rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
  xgo_run 406
  have full : (BitVec.ofNat 64 l.length + 1#64).toNat ≤ (BitVec.ofNat 64 room).toNat ↔
      l.length + 1 ≤ room := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine leads_name (fun mid => ConnectCode G mid ∧
    Changes [(u 4 + 18446744073709551288#64, 328)] heap mid ∧ RepeatKept u p c mid ∧
    RepeatBody (u 4) a txs.length i tx mid ∧
    keyAt mid (u 4 + 18446744073709551364#64) 36 = spendKey (outAt tx j) ∧
    readLE mid (u 4 + 18446744073709551608#64) 8 = u 5)
    ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, by region,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, keyAt_spend ?_ ?_, ?_⟩ ?_
  case refine_12 => simp only [readMemory]
  case refine_9 => exact id.same (Hash256.length_val _) (by region)
  case refine_10 => exact id.same (Hash256.length_val _) (by region)
  case refine_11 =>
    simp only [BitVec.add_assoc, addLiterals, readMemory]
    apply BitVec.eq_of_toNat_eq
    rw [UInt32.toNat_ofNat_of_lt' (show j < 4294967296 by omega)]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_zero]
    omega
  case refine_13 =>
    clear sigs scripts merkle sizes code connect
    intro mid ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, stores, kept, body, tmp, saved'⟩
    obtain ⟨now, pools⟩ := now.commit (pool.join (cache.join other)) (stores.mono (by simp))
    have same₁ := (pool.join (cache.join other)).same (by region) stores
    have back' : readLE mid (u 4) 8 = readLE start (u 4) 8 := by simp only [readMemory]
    by_cases more : l.length < room
    · rw [ite_eq_left (full.mpr more)]
      refine leads_repeatWrite (room := room) (l := l) (o := outAt tx j) (j := j) (p := p) (c := c)
        (a := a) (i := i) (tx := tx) lib ready' big (by xgo_midway)
        ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now.cheaper (Nat.le_add_right _ _),
          pools.split.1, pools.split.2.split.1, pools.split.2.split.2, far, off,
          coins.same lib.maps fun s mem => same₁ s (List.mem_append_left _ mem),
          fun s mem => same_trans (older s mem) (same₁ s
            (List.mem_append_right _ (List.mem_append_left _ mem))),
          fun s mem => (fresh s mem).last (pools.split.1.held s mem)⟩ kept body
        (array.same (same₁ _ (List.mem_append_right _ (List.mem_append_right _ (.head _))))
          (pools.split.2.split.2.held _ (.head _))) more tmp ?_ ?_ ?_ ?_ ?_ ?_
        fun q g heap => next q g heap d room
      all_goals simp only [↓readPut]
      all_goals rw [BitVec.ofNat_add]
    · rw [ite_eq_right (full.not.mpr more)]
      obtain rfl : room = l.length := by omega
      refine leads_repeatGrow lib gl deep ready' big (by xgo_midway) ⟨⟨⟨sigs, scripts, merkle,
        sizes, code⟩, connect⟩, now, pools.split.1, pools.split.2.split.1, pools.split.2.split.2,
        far, off, coins.same lib.maps fun s mem => same₁ s (List.mem_append_left _ mem),
        fun s mem => same_trans (older s mem) (same₁ s (List.mem_append_right _
          (List.mem_append_left _ mem))), fun s mem => (fresh s mem).last
            (pools.split.1.held s mem)⟩ kept body
        (array.same (same₁ _ (List.mem_append_right _ (List.mem_append_right _ (.head _))))
          (pools.split.2.split.2.held _ (.head _))) few tmp cheap ?_ ?_ ?_ ?_ next
      all_goals simp only [↓readPut]
      all_goals rw [BitVec.ofNat_add]
  all_goals simp only [readMemory]

/-- The outpoints from the number `j` on. -/
theorem outAt_drop (lt : j < tx.body.outputs.val.length) :
    (tx.body.creates.map Prod.fst).drop j =
      outAt tx j :: (tx.body.creates.map Prod.fst).drop (j + 1) := by
  rw [← List.map_drop, creates_drop lt, List.map_cons, List.map_drop]
  rfl

set_option maxRecDepth 65536 in
/-- The loop appends the outpoints from the number `j` on. The slice has at most `N` of them in the
end. -/
theorem leads_repeatOuts {N : Nat} {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (deep : G.deep ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 7, 8), (u 0 + 184#64, 8)] D cost)
    (big : 328 ≤ D) (few : N < 2 ^ 24) (small : tx.body.outputs.val.length < 2 ^ 31) (rest : Nat) :
    ∀ (j : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (l : List OutPoint) (d : Word)
      (room : Nat), j + rest = tx.body.outputs.val.length → l.length + rest ≤ N →
    Midway G 320 u start q heap →
    RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new
      (k + rest * (G.fee + 144 * N)) p bs txs hs₀ hs cs [(d, 36 * room)] n t m₀ heap →
    RepeatKept u p c heap → RepeatBody (u 4) a txs.length i tx heap →
    NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l heap →
    RepeatRegs (u 4) d tx l.length room j q →
    (∀ q g heap d room l', l' = l ++ (tx.body.creates.map Prod.fst).drop j →
      RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new k p bs txs hs₀ hs cs
        [(d, 36 * room)] n t m₀ heap →
      Midway G 320 u start q heap → RepeatKept u p c heap →
      RepeatBody (u 4) a txs.length i tx heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l' heap → q 3 = BitVec.ofNat 64 room →
      q 6 = d → q 7 = BitVec.ofNat 64 l'.length →
      Leads G.p G.lib ⟨0x7cbbf1#64, q, g, heap, fs⟩ post) →
    Leads G.p G.lib ⟨0x7cbce0#64, q, g, heap, fs⟩ post := by
  induction rest with
  | zero =>
    intro j q g heap l d room eq le mid state kept body array regs done
    obtain rfl : j = tx.body.outputs.val.length := by omega
    have whole := state
    obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, cache, other, far, off,
      coins, older, fresh⟩ := state
    obtain ⟨at0, at1, at2, at3, at6, at7⟩ := regs
    have ready' := ready
    xgo_resume 320
    xgo_run 390
    rw [ite_eq_left le_rfl]
    refine done _ _ heap d room l ?_ (by simpa using whole) (by xgo_midway) kept body array
      (by simp only [at3]) (by simp only [at6]) (by simp only [at7])
    rw [List.drop_eq_nil_of_le (by simp [TxBody.creates]), List.append_nil]
  | succ rest ih =>
    intro j q g heap l d room eq le mid state kept body array regs done
    have lt : j < tx.body.outputs.val.length := by omega
    refine leads_repeatPush (k := k + rest * (G.fee + 144 * N)) (e := G.fee + 144 * N) lib gl deep
      ready big mid (by rw [Nat.add_assoc, ← Nat.succ_mul]; exact state) kept body array
      (by omega) lt small (by omega) regs
      fun q g heap d room state mid kept body array regs =>
        ih (j + 1) q g heap _ d room (by omega) (by simp; omega) mid state kept body array regs
          fun q g heap d room l' eq' => done q g heap d room l' ?_
    rw [eq', outAt_drop lt, List.append_assoc, List.singleton_append]

end BtcLean.Impl.ISA.X86.Chain
