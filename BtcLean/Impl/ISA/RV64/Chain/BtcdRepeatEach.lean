import BtcLean.Impl.ISA.BlockRules.CoinRepeats
import BtcLean.Impl.ISA.RV64.Chain.BtcdRepeatPush

/-!
  # The outpoints of all transactions in btcd's checkBIP0030 on RV64

  Checked claims:
  * `leads_repeatEach`: `checkBIP0030` collects the outpoints of all outputs of a block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {u : Nat → Word}
  {n depth k N : Nat} {p a c x v b : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ cs ks new : List (Word × Nat)} {t : CoinTable} {m : Memory}

/-- Collecting the outpoints takes at most this much from the heap. The array has at most `N` of
them. -/
def repeatEachCost (G : Program) (N : Nat) : List Tx → Nat
  | [] => 0
  | tx :: txs => idCost G tx + tx.body.outputs.val.length * (G.fee + 144 * N) +
      repeatEachCost G N txs

/-- The registers at the head of the loop over the transactions. -/
structure RepeatHead (G : Program) (x a d : Word) (count len room i : Nat) (q : Nat → Word) :
    Prop where
  /-- The stack pointer. -/
  top : q 2 = x + 18446744073709551296#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The number of the transaction. -/
  index : q 5 = BitVec.ofNat 64 i
  /-- The number of outpoints in the array. -/
  len : q 6 = BitVec.ofNat 64 len
  /-- The array. -/
  data : q 7 = d
  /-- The capacity. -/
  cap : q 8 = BitVec.ofNat 64 room
  /-- The place of the transaction. -/
  place : q 10 = a + BitVec.ofNat 64 (8 * i)
  /-- The number of transactions. -/
  count : q 11 = BitVec.ofNat 64 count

/-- The function has written to its frame. -/
theorem RepeatState.step {d x : Word} {room : Nat} {l : List OutPoint} {heap last : Memory}
    (lib : CoinRuntime G V)
    (state : RepeatState G S V A x v b depth new k p bs txs hs₀ hs cs [(d, 36 * room)] n t m heap)
    (array : NeedAt G A d room l heap) (code : ConnectCode G.p last)
    (stores : Changes [(x + 18446744073709551296#64, 320)] heap last) :
    RepeatState G S V A x v b depth new k p bs txs hs₀ hs cs [(d, 36 * room)] n t m last ∧
      NeedAt G A d room l last := by
  obtain ⟨-, now, pool, cache, other, far, off, coins, same, fresh⟩ := state
  have still := (pool.join (cache.join other)).same (w := repeatWrites x) (by region)
    (stores.mono (by simp))
  obtain ⟨now, pools⟩ := now.commit (pool.join (cache.join other)) (stores.mono (by simp))
  have other := pools.split.2.split.2
  exact ⟨⟨code, now, pools.split.1, pools.split.2.split.1, other, far, off,
    coins.same lib.maps fun s mem => still s (List.mem_append_left _ mem),
    fun s mem => same_trans (same s mem) (still s (List.mem_append_right _
      (List.mem_append_left _ mem))), fun s mem => (fresh s mem).last (pools.split.1.held s mem)⟩,
    array.same (still _ (List.mem_append_right _ (List.mem_append_right _ (.head _))))
      (other.held _ (.head _))⟩

set_option maxRecDepth 65536 in
/-- The loop collects the outpoints from the transaction with the number `i` on. -/
theorem leads_repeatEach {post : State → Prop} (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (rows : Pointers G S (BoxAt G S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, Bounded tx) (few : txs.length < 2 ^ 31) (most : N < 2 ^ 24)
    (deep : G.deep + 240 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551296#64, 320))
    (away : Separate (repeatWrites (u 2)) [(u 13, 8), (u 10 + 184#64, 8)]) (r : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (heap : Memory) (hs new : List (Word × Nat)) (l : List OutPoint)
      (d : Word) (room : Nat), i + r = txs.length →
      l.length + (createdBy (txs.drop i)).length ≤ N →
    RepeatState G S V A (u 2) (u 13) (u 10) depth new (k + repeatEachCost G N (txs.drop i)) p bs txs
      hs₀ hs cs [(d, 36 * room)] n t m heap →
    RepeatKept u txs.length p c heap → NeedAt G A d room l heap →
    RepeatHead G (u 2) a d txs.length l.length room i q →
    (∀ q heap hs new d room l', l' = l ++ createdBy (txs.drop i) →
      RepeatState G S V A (u 2) (u 13) (u 10) depth new k p bs txs hs₀ hs cs
        [(d, 36 * room)] n t m heap →
      RepeatKept u txs.length p c heap → NeedAt G A d room l' heap →
      readLE heap (u 2 + 18446744073709551496#64) 8 = BitVec.ofNat 64 l'.length →
      readLE heap (u 2 + 18446744073709551544#64) 8 = d →
      RepeatHead G (u 2) a d txs.length l'.length room txs.length q →
      Leads G.p G.lib ⟨0x305c78#64, q, heap⟩ post) →
    Leads G.p G.lib ⟨0x2fb774#64, q, heap⟩ post := by
  induction r with
  | zero =>
    intro i q heap hs new l d room eq le state kept array regs done
    obtain rfl : i = txs.length := by omega
    have whole := state
    obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, -⟩ := state
    obtain ⟨back, chain, saved, count, map, cached⟩ := kept
    obtain ⟨top, thread, at5, at6, at7, at8, at10, at11⟩ := regs
    obtain ⟨clear, clear', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear clear'
    have still := now.world.still
    have skirts := now.skirts
    go_run
    rw [ite_eq_left le_rfl]
    obtain ⟨state, array⟩ := whole.step lib array (last := Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 heap (u 2 + 18446744073709551496#64) (BitVec.ofNat 64 l.length))
        (u 2 + 18446744073709551544#64) d) ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity,
          code⟩, connect⟩ (by region)
    refine done q _ hs new d room l (by rw [List.drop_length]; simp [createdBy])
      (by simpa [repeatEachCost] using state) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ array ?_ ?_
      ⟨top, thread, at5, at6, at7, at8, at10, at11⟩ <;> simp only [readMemory]
  | succ r ih =>
    intro i q heap hs new l d room eq le state kept array regs done
    have lt : i < txs.length := by omega
    have bound := small _ (List.getElem_mem lt)
    obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool, cache,
      other, far, off, coins, same, fresh⟩ := state
    have kept' := kept
    obtain ⟨back, chain, saved, count, map, cached⟩ := kept
    obtain ⟨top, thread, at5, at6, at7, at8, at10, at11⟩ := regs
    obtain ⟨shown, own', box⟩ := rows.at_ lt
    have away' := away
    delta repeatWrites repeatHolds at *
    obtain ⟨clear, clear', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear clear'
    have still := now.world.still
    have skirts := now.skirts
    have here := at_bs i lt
    have drops : createdBy (txs.drop i) = txs[i].body.creates.map Prod.fst ++
        createdBy (txs.drop (i + 1)) := by
      rw [List.drop_eq_getElem_cons lt]
      rfl
    have cost : repeatEachCost G N (txs.drop i) = idCost G txs[i] +
        txs[i].body.outputs.val.length * (G.fee + 144 * N) +
          repeatEachCost G N (txs.drop (i + 1)) := by
      rw [List.drop_eq_getElem_cons lt, repeatEachCost]
    generalize at_a : a + BitVec.ofNat 64 (8 * i) = z at *
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run
    refine leads_coinId (i := i) (tx := txs[i]) lib.maps now pool (cache.join other) far coins
      lib.rt lib.msg gl.types gl.types' jumps merkle sizes ?_ (List.getElem?_eq_getElem lt) bound.1
      ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ (by rw [cost]; omega) ?_ ?next
    case next =>
      go_next y mid ⟨others, bytes, ⟨hs', coins, pool, far, more, mem⟩, shown', value⟩
      have state : RepeatState G S V A (u 2) (u 13) (u 10) depth new (k + repeatEachCost G N
          (txs.drop (i + 1)) + txs[i].body.outputs.val.length * (G.fee + 144 * N)) p bs txs hs₀ hs'
          cs [(d, 36 * room)] n t m mid :=
        ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩,
          now.cheaper (by omega), pool, others.split.1, others.split.2, far, off, coins,
          fun s mem => same_trans (same s mem) (bytes s (List.mem_append_left _ mem)),
          fun s mem => (more s mem).trace fresh⟩
      replace array := array.same (bytes _ (List.mem_append_right _ (.head _)))
        (others.held _ (List.mem_append_right _ (.head _)))
      have spot := pool.away _ mem
      have msg := box.shown
      have msg' := box.own
      have body := box.msg.shown
      have body' := box.msg.own
      have outs := box.msg.outs.len
      simp only [BitVec.add_assoc, addLiterals] at outs
      go_run 0xba
      go_copy last
      have key : Symbolic.Bytes last (u 2 + 18446744073709551380#64) txs[i].txid.bytes :=
        fun i lt => (copy i (by simpa using lt)).trans
          (value.same (Hash256.length_val _) (by region) i lt)
      go_run 0x17a
      obtain ⟨state, array⟩ := state.step lib array (last := Btcd.RiscV.storeLE 8 last
        (u 2 + 18446744073709551512#64) (BitVec.ofNat 64 txs[i].body.outputs.val.length))
        ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ (by region)
      rw [drops, List.length_append, List.length_map] at le
      have number : txs[i].body.creates.length = txs[i].body.outputs.val.length := by
        simp [TxBody.creates]
      refine leads_repeatOuts (N := N) (a := a) (i := i) (tx := txs[i]) (p := p) (c := c) lib gl
        (Nat.le_of_add_right_le deep) frame away' most bound.2.2.1
        txs[i].body.outputs.val.length 0 _ _ l d room _ (Nat.zero_add _) (by omega) state
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_,
          key.same (Hash256.length_val _) (by region)⟩ array ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        fun q heap d room new l' eq' state kept body array top thread at6 at7 at8 => ?_
      case refine_17 =>
        clear jumps reads sigs scripts merkle sizes sanity code connect
        have code := state.code.connect
        have kept' := kept
        obtain ⟨-, -, -, count, -, -⟩ := kept
        obtain ⟨index, place, -, -⟩ := body
        go_run 0x74
        rw [List.drop_zero] at eq'
        refine ih (i + 1) _ heap hs' new l' d room (by omega)
          (by rw [eq', List.length_append, List.length_map]; omega) state kept' array
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ fun q heap hs new d room l'' eq'' =>
            done q heap hs new d room l'' ?_
        case refine_9 => rw [eq'', eq', drops, List.append_assoc]
        all_goals simp only [↓readPut]
        · exact (BitVec.ofNat_add i 1).symm
        · rw [Nat.mul_succ, BitVec.ofNat_add]
      all_goals first | simp only [↓readPut] | simp only [readMemory, at_a]
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
