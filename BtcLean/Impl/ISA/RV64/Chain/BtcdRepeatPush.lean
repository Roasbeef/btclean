import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedGrow
import BtcLean.Impl.ISA.RV64.Chain.BtcdRepeatWrite

/-!
  # The outpoints of one transaction in btcd's checkBIP0030 on RV64

  Checked claims:
  * `leads_repeatGrow`: `checkBIP0030` moves the slice to a new array if there is no room, and
    appends an outpoint.
  * `leads_repeatPush`: it appends the outpoint of one output.
  * `leads_repeatOuts`: it appends the outpoints of all outputs of a transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {u : Nat → Word}
  {n depth k room i j : Nat} {p a c d x v b : Word} {bs : List Word} {txs : List Tx} {tx : Tx}
  {hs hs₀ cs ks new : List (Word × Nat)} {t : CoinTable} {l : List OutPoint} {o : OutPoint}
  {m : Memory}

/-- The outpoint of the output with the number `j`. -/
abbrev outAt (tx : Tx) (j : Nat) : OutPoint := ⟨tx.txid, UInt32.ofNat j⟩

set_option maxRecDepth 65536 in
/-- The slice has no room, and it moves to a new array. The outpoint is in the frame. -/
theorem leads_repeatGrow {e : Nat} {post : State → Prop} {q : Nat → Word} {heap : Memory}
    (lib : CoinRuntime G V) (gl : CoinInputs G S) (deep : G.deep ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551296#64, 320))
    (away : Separate (repeatWrites (u 2)) [(u 13, 8), (u 10 + 184#64, 8)])
    (state : RepeatState G S V A (u 2) (u 13) (u 10) depth new (k + e) p bs txs hs₀ hs cs
      [(d, 36 * l.length)] n t m heap)
    (kept : RepeatKept u txs.length p c heap) (body : RepeatBody (u 2) a i tx heap)
    (array : NeedAt G A d l.length l heap) (few : l.length + 1 < 2 ^ 24)
    (tmp : keyAt heap (u 2 + 18446744073709551380#64) 36 = spendKey o)
    (cheap : G.fee + 4 * (36 * (l.length + 1)) ≤ e)
    (top : q 2 = u 2 + 18446744073709551296#64) (thread : q 27 = G.thread) (at7 : q 7 = d)
    (at11 : q 11 = BitVec.ofNat 64 l.length + 1#64) (at6 : q 6 = BitVec.ofNat 64 l.length)
    (at9 : q 9 = BitVec.ofNat 64 j)
    (next : ∀ q heap d room new,
      RepeatState G S V A (u 2) (u 13) (u 10) depth new k p bs txs hs₀ hs cs
        [(d, 36 * room)] n t m heap →
      RepeatKept u txs.length p c heap → RepeatBody (u 2) a i tx heap →
      NeedAt G A d room (l ++ [o]) heap →
      RepeatRegs G (u 2) d tx (l ++ [o]).length room (j + 1) q →
      Leads G.p G.lib ⟨0x2fb87a#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fb888#64, q, heap⟩ post := by
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool, cache,
    other, far, off, coins, same, fresh⟩ := state
  obtain ⟨back, chain, saved, count, map, cached⟩ := kept
  obtain ⟨index, place, outs, id⟩ := body
  have away' := away
  delta repeatWrites repeatHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have still := now.world.still
  have skirts := now.skirts
  have fits := array.fits
  have small := array.small
  have own : Within S.I (0x52c880#64, 48) := gl.outPoint.own
  have size : readLE S.start 0x52c880#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  have shown : Shown G.p.readable 4 (d, 36 * l.length) := array.cells.toShown
  go_run 0x198
  refine leads_name (fun mid => ConnectCode G.p mid ∧
    Changes [(u 2 + 18446744073709551296#64, 320)] heap mid ∧ RepeatKept u txs.length p c mid ∧
    RepeatBody (u 2) a i tx mid ∧ Same (u 2 + 18446744073709551380#64, 36) heap mid ∧
    readLE mid (u 2 + 18446744073709551488#64) 8 = BitVec.ofNat 64 j)
    ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, by region,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, id.same (Hash256.length_val _) (by region)⟩,
      by region, ?_⟩ ?_
  case refine_11 =>
    clear jumps reads sigs scripts merkle sizes sanity code connect back chain saved count map
      cached index place outs id
    intro mid ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, stores,
      ⟨back, chain, saved, count, map, cached⟩, ⟨index, place, outs, id⟩, near, number⟩
    have same₁ := (pool.join (cache.join other)).same (by region) stores
    obtain ⟨now, pools⟩ := now.commit (pool.join (cache.join other)) (stores.mono (by simp))
    replace array := array.same (same₁ _ (List.mem_append_right _ (List.mem_append_right _
      (.head _)))) (pools.held _ (List.mem_append_right _ (List.mem_append_right _ (.head _))))
    replace fresh := fun s mem => (fresh s mem).last (pools.held s (List.mem_append_left _ mem))
    replace coins := coins.same lib.maps fun s mem => same₁ s (List.mem_append_left _ mem)
    replace same := fun s mem => same_trans (same s mem) (same₁ s (List.mem_append_right _
      (List.mem_append_left _ mem)))
    replace tmp := (key_same near).trans tmp
    clear stores same₁ near
    have still := now.world.still
    have skirts := now.skirts
    have fresh₂ := array.made
    obtain ⟨now, pools, spot⟩ := now.pick (s := (d, 36 * l.length)) (ks := hs ++ cs)
      pools (by simp) (fun s mem => by
        simp only [List.mem_append] at mem ⊢; tauto) fun s mem =>
          (List.mem_append.mp mem).elim
            (fun mem => (far s mem _ (List.mem_append_right _ (.head _))).symm)
            fun mem => (off s mem _ (.head _)).symm
    have was := pools
    have able := now.able
    have living := now.live
    have beyond : ∀ (last : Memory) s, Fresh G mid last [] s → Away s ((d, 36 * l.length) ::
        repeatHolds (u 2) (u 13) (u 10)) := fun last s new =>
      now.away new (fun s mem => ⟨s, mem, .refl⟩) fun _ mem => nomatch mem
    go_run
    go_keep pools lib.msg.growSlice S _ _ 36 l.length 1 l.length 4 with q last
      ⟨room, enough, bound, len, cap, made, cells, copy⟩
    · exact (BitVec.ofNat_add _ 1).symm
    have spot' := beyond _ _ made
    replace pools := pools.cons_stores was able (by region) made
    have grown := bytes
    go_run 0x11a
    have slots : RepeatKept u txs.length p c last := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have parts : RepeatBody (u 2) a i tx last := by
      refine ⟨?_, ?_, ?_, id.same (Hash256.length_val _) (by region)⟩ <;> simp only [readMemory]
    have tmp' : keyAt last (u 2 + 18446744073709551380#64) 36 = spendKey o := by
      refine (key_same (?_ : Same (u 2 + 18446744073709551380#64, 36) mid last)).trans tmp
      region
    have made₂ := (made.chain (old' := []) (fun _ mem => nomatch mem) living).last
      (now.held _ (.head _))
    have clear₁ := fun s mem => pools.away s mem _ (.head _)
    obtain ⟨now, pools⟩ := now.unpick pools spot'
    replace pools := pools.less (qs := repeatHolds (u 2) (u 13) (u 10)) fun s mem =>
      ⟨s, .tail _ mem, .refl⟩
    have now : Now G S A (u 2 + 18446744073709551296#64) depth (repeatWrites (u 2))
      (repeatHolds (u 2) (u 13) (u 10)) _ k last := now.less (fun s mem => ⟨s, .tail _ mem, .refl⟩)
        (fun s mem => ⟨s, .tail _ mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩) le_rfl (by omega)
    refine leads_repeatWrite (d := q 10) (room := room) (l := l) (o := o) (j := j) (p := p) (c := c)
      (a := a) (i := i) (tx := tx) lib frame away'
      ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now,
        pools.sub fun s mem => ?_, pools.sub fun s mem => ?_, pools.sub fun s mem => ?_,
        fun s mem => ?_, fun s mem => ?_,
        coins.same lib.maps fun s mem => grown s (List.mem_append_left _ mem),
        fun s mem => same_trans (same s mem) (grown s (List.mem_append_right _ mem)),
        fun s mem => (fresh s mem).last (pools.held s (.tail _ (List.mem_append_left _ mem)))⟩
      slots parts (array.moved copy (by omega) (by omega) cells made₂) (by omega) tmp' ?_ ?_ ?_ ?_
      ?_ ?_ fun q heap => next q heap _ room _
    · exact .tail _ (List.mem_append_left _ mem)
    · exact .tail _ (List.mem_append_right _ mem)
    · exact List.mem_singleton.mp mem ▸ .head _
    · exact fun t one => (List.mem_append.mp one).elim
        (fun one => far s mem t (List.mem_append_left _ one))
        fun one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_left _ mem)
    · exact fun t one => List.mem_singleton.mp one ▸ clear₁ s (List.mem_append_right _ mem)
    all_goals simp only [↓readPut]
    exact BitVec.ofNat_add _ 1
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The function appends the outpoint of the output with the number `j`. -/
theorem leads_repeatPush {e : Nat} {post : State → Prop} {q : Nat → Word} {heap : Memory}
    (lib : CoinRuntime G V) (gl : CoinInputs G S) (deep : G.deep ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551296#64, 320))
    (away : Separate (repeatWrites (u 2)) [(u 13, 8), (u 10 + 184#64, 8)])
    (state : RepeatState G S V A (u 2) (u 13) (u 10) depth new (k + e) p bs txs hs₀ hs cs
      [(d, 36 * room)] n t m heap)
    (kept : RepeatKept u txs.length p c heap) (body : RepeatBody (u 2) a i tx heap)
    (array : NeedAt G A d room l heap) (few : l.length + 1 < 2 ^ 24)
    (lt : j < tx.body.outputs.val.length) (small : tx.body.outputs.val.length < 2 ^ 31)
    (cheap : G.fee + 4 * (36 * (l.length + 1)) ≤ e)
    (regs : RepeatRegs G (u 2) d tx l.length room j q)
    (next : ∀ q heap d room new,
      RepeatState G S V A (u 2) (u 13) (u 10) depth new k p bs txs hs₀ hs cs
        [(d, 36 * room)] n t m heap →
      RepeatKept u txs.length p c heap → RepeatBody (u 2) a i tx heap →
      NeedAt G A d room (l ++ [outAt tx j]) heap →
      RepeatRegs G (u 2) d tx (l ++ [outAt tx j]).length room (j + 1) q →
      Leads G.p G.lib ⟨0x2fb87a#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fb87a#64, q, heap⟩ post := by
  have whole := state
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool, cache,
    other, far, off, coins, same, fresh⟩ := state
  have kept' := kept
  obtain ⟨back, chain, saved, count, map, cached⟩ := kept
  have body' := body
  obtain ⟨index, place, outs, id⟩ := body
  obtain ⟨top, thread, at9, at5, at8, at6, at7⟩ := regs
  have away' := away
  delta repeatWrites repeatHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have still := now.world.still
  have skirts := now.skirts
  have fits := array.fits
  have small := array.small
  go_run
  rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
  go_run
  have full : (BitVec.ofNat 64 l.length + 1#64).toNat ≤ (BitVec.ofNat 64 room).toNat ↔
      l.length + 1 ≤ room := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine leads_name (fun mid => ConnectCode G.p mid ∧
    Changes [(u 2 + 18446744073709551296#64, 320)] heap mid ∧ RepeatKept u txs.length p c mid ∧
    RepeatBody (u 2) a i tx mid ∧
    keyAt mid (u 2 + 18446744073709551380#64) 36 = spendKey (outAt tx j))
    ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, by region,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, keyAt_spend ?_ ?_⟩ ?_
  case refine_10 => exact id.same (Hash256.length_val _) (by region)
  case refine_11 => exact id.same (Hash256.length_val _) (by region)
  case refine_12 =>
    simp only [BitVec.add_assoc, addLiterals, readMemory]
    rw [height_stored (by omega)]
    exact congrArg _ (UInt32.toNat_ofNat_of_lt' (show j < 4294967296 by omega)).symm
  case refine_13 =>
    clear jumps reads sigs scripts merkle sizes sanity code connect
    intro mid ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, stores,
      kept, body, tmp⟩
    have still := now.world.still
    obtain ⟨now, pools⟩ := now.commit (pool.join (cache.join other)) (stores.mono (by simp))
    have same₁ := (pool.join (cache.join other)).same (by region) stores
    by_cases more : l.length < room
    · rw [ite_eq_left (full.mpr more)]
      refine leads_repeatWrite (room := room) (l := l) (o := outAt tx j) (j := j) (p := p) (c := c)
        (a := a) (i := i) (tx := tx) lib frame away'
        ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩,
          now.cheaper (Nat.le_add_right _ _), pools.split.1, pools.split.2.split.1,
          pools.split.2.split.2, far, off, coins.same lib.maps fun s mem => same₁ s
            (List.mem_append_left _ mem), fun s mem => same_trans (same s mem) (same₁ s
              (List.mem_append_right _ (List.mem_append_left _ mem))),
          fun s mem => (fresh s mem).last (pools.split.1.held s mem)⟩ kept body
        (array.same (same₁ _ (List.mem_append_right _ (List.mem_append_right _ (.head _))))
          (pools.split.2.split.2.held _ (.head _))) more tmp ?_ ?_ ?_ ?_ ?_ ?_
        fun q heap => next q heap d room new
      all_goals simp only [↓readPut]
    · rw [ite_eq_right (full.not.mpr more)]
      obtain rfl : room = l.length := by omega
      exact leads_repeatGrow lib gl deep frame away' ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes,
        sanity, code⟩, connect⟩, now, pools.split.1, pools.split.2.split.1, pools.split.2.split.2,
        far, off, coins.same lib.maps fun s mem => same₁ s (List.mem_append_left _ mem),
        fun s mem => same_trans (same s mem) (same₁ s (List.mem_append_right _
          (List.mem_append_left _ mem))), fun s mem => (fresh s mem).last
            (pools.split.1.held s mem)⟩ kept body
        (array.same (same₁ _ (List.mem_append_right _ (List.mem_append_right _ (.head _))))
          (pools.split.2.split.2.held _ (.head _))) few tmp cheap (by simp only [↓readPut])
        (by simp only [↓readPut]) (by simp only [↓readPut])
        (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
        next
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
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551296#64, 320))
    (away : Separate (repeatWrites (u 2)) [(u 13, 8), (u 10 + 184#64, 8)]) (few : N < 2 ^ 24)
    (small : tx.body.outputs.val.length < 2 ^ 31) (r : Nat) :
    ∀ (j : Nat) (q : Nat → Word) (heap : Memory) (l : List OutPoint) (d : Word) (room : Nat)
      (new : List (Word × Nat)), j + r = tx.body.outputs.val.length → l.length + r ≤ N →
    RepeatState G S V A (u 2) (u 13) (u 10) depth new (k + r * (G.fee + 144 * N)) p bs txs hs₀ hs cs
      [(d, 36 * room)] n t m heap →
    RepeatKept u txs.length p c heap → RepeatBody (u 2) a i tx heap → NeedAt G A d room l heap →
    RepeatRegs G (u 2) d tx l.length room j q →
    (∀ q heap d room new l', l' = l ++ (tx.body.creates.map Prod.fst).drop j →
      RepeatState G S V A (u 2) (u 13) (u 10) depth new k p bs txs hs₀ hs cs
        [(d, 36 * room)] n t m heap →
      RepeatKept u txs.length p c heap → RepeatBody (u 2) a i tx heap →
      NeedAt G A d room l' heap → q 2 = u 2 + 18446744073709551296#64 → q 27 = G.thread →
      q 6 = BitVec.ofNat 64 room → q 7 = d → q 8 = BitVec.ofNat 64 l'.length →
      Leads G.p G.lib ⟨0x2fb760#64, q, heap⟩ post) →
    Leads G.p G.lib ⟨0x2fb87a#64, q, heap⟩ post := by
  induction r with
  | zero =>
    intro j q heap l d room new eq le state kept body array regs done
    obtain rfl : j = tx.body.outputs.val.length := by omega
    have code := state.code.connect
    obtain ⟨top, thread, at9, at5, at8, at6, at7⟩ := regs
    go_run
    rw [ite_eq_left le_rfl]
    refine done q heap d room new l ?_ (by simpa using state) kept body array top thread at6 at7 at8
    rw [List.drop_eq_nil_of_le (by simp [TxBody.creates]), List.append_nil]
  | succ r ih =>
    intro j q heap l d room new eq le state kept body array regs done
    have lt : j < tx.body.outputs.val.length := by omega
    refine leads_repeatPush (k := k + r * (G.fee + 144 * N)) (e := G.fee + 144 * N) lib gl deep
      frame away (by rw [Nat.add_assoc, ← Nat.succ_mul]; exact state) kept body array (by omega) lt
      small (by omega) regs fun q heap d room new state kept body array regs =>
        ih (j + 1) q heap _ d room new (by omega) (by simp; omega) state kept body array regs
          fun q heap d room new l' eq' => done q heap d room new l' ?_
    rw [eq', outAt_drop lt, List.append_assoc, List.singleton_append]

end BtcLean.Impl.ISA.RV64.Chain
