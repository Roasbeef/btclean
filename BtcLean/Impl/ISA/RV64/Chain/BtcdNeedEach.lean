import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedInputs

/-!
  # The transactions of a block in btcd's findInputsToFetch on RV64

  Checked claims:
  * `leads_needEach`: `findInputsToFetch` looks at the transactions after the coinbase.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {A : Activation}
  {u : Nat → Word} {height : Nat} {p a v b : Word} {bs : List Word} {txs : List Tx}
  {hs₀ ms : List (Word × Nat)} {depth k cap N L : Nat}

/-- The number of inputs. -/
def inCount (txs : List Tx) : Nat := (txs.map fun tx => tx.body.inputs.val.length).sum

set_option maxRecDepth 65536 in
/-- The loop looks at the transactions from the number `i + 1` on. -/
theorem leads_needEach {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places_ : PlaceLibrary G M)
    (rows : Pointers G S (BoxAt G S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, Bounded tx) (few : txs.length < 2 ^ 31) (low : height < 2 ^ 31)
    (deep : G.deep + 584 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551008#64, 608))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 16))
    (view : Shown G.p.readable 8 (v, 8)) (block : Shown G.p.readable 8 (b, 104))
    (away : Separate (needWrites (u 2)) [(v, 8), (b + 64#64, 4)]) (most : L < 2 ^ 24)
    (rest : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (heap : Memory) (hs new : List (Word × Nat)) (d : Word)
      (room n : Nat) (t : CoinTable) (l : List OutPoint),
      i + rest + 1 = txs.length →
    NeedState G S V M A (u 2) v b depth new
      (k + inCount (txs.tail.drop i) * needCost G V txs N L) p bs txs hs₀ hs ms
      [(d, 36 * room)] n t (places txs) txs.length heap →
    NeedKept u v b a height txs.length cap p heap → NeedAt G A d room l heap →
    readLE heap (u 2 + 18446744073709551192#64) 8 = BitVec.ofNat 64 (txs.length - 1) →
    n + inCount (txs.tail.drop i) * outCount txs ≤ N →
    l.length + inCount (txs.tail.drop i) ≤ L →
    NeedRegs G (u 2) a d txs.length i room l.length q →
    (∀ q heap hs new d room x,
      x = CoinTable.needs txs height (txs.tail.zipIdx.drop i) (t, l) →
      NeedState G S V M A (u 2) v b depth new k p bs txs hs₀ hs ms [(d, 36 * room)]
        (n + inCount (txs.tail.drop i) * outCount txs) x.1 (places txs) txs.length heap →
      NeedKept u v b a height txs.length cap p heap → NeedAt G A d room x.2 heap →
      x.2.length ≤ l.length + inCount (txs.tail.drop i) →
      q 2 = u 2 + 18446744073709551008#64 → q 27 = G.thread → q 5 = BitVec.ofNat 64 room →
      q 10 = d → q 12 = BitVec.ofNat 64 x.2.length →
      Leads G.p G.lib ⟨0x2f3446#64, q, heap⟩ post) →
    Leads G.p G.lib ⟨0x2f3298#64, q, heap⟩ post := by
  induction rest with
  | zero =>
    intro i q heap hs new d room n t l eq state kept list most' bound bound' regs done
    have code := state.code.coins
    obtain ⟨top, thread, room', place, most'', data, index, count⟩ := regs
    have none : txs.tail.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    have none' : txs.tail.zipIdx.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [none] at done state
    rw [none'] at done
    go_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    refine done _ _ hs new d room (t, l) rfl ?_ kept list (Nat.le_add_right _ _) top thread room'
      data count
    simpa [inCount] using state
  | succ rest ih =>
    intro i q heap hs new d room n t l eq state kept list most' bound bound' regs done
    have lt : i + 1 < txs.length := by omega
    have lt' : i < txs.tail.length := by simp; omega
    obtain ⟨shown, own, box⟩ := rows.at_ lt
    have msg := box.msg
    have next : txs.tail.drop i = txs[i + 1] :: txs.tail.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons lt', List.getElem_tail]
    have next' : txs.tail.zipIdx.drop i = (txs[i + 1], i) :: txs.tail.zipIdx.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using lt')]
      simp
    have sum : inCount (txs.tail.drop i) =
        txs[i + 1].body.inputs.val.length + inCount (txs.tail.drop (i + 1)) := by
      rw [next]
      rfl
    rw [sum] at state bound bound' done
    rw [next'] at done
    have len := slots_length txs[i + 1]
    have few' := (small _ (List.getElem_mem lt)).2.1
    rw [← len] at state bound bound' done few'
    rw [Nat.add_mul, Nat.add_comm (_ * _), ← Nat.add_assoc] at state
    rw [Nat.add_mul, ← Nat.add_assoc] at bound
    obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, mine, other, far,
      off, coins, ⟨f, map, at_f⟩, fresh⟩ := state
    obtain ⟨back, saved, saved', list', count', room', map', at_b⟩ := kept
    obtain ⟨top, thread, room_, place, most'', data, index, count⟩ := regs
    replace place := place lt
    have away' := away
    delta needWrites needHolds at *
    obtain ⟨clear, clear', clear'', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear clear' clear''
    have still := now.world.still
    have skirts := now.skirts
    obtain ⟨first, first', first'', -⟩ := box
    obtain ⟨tag, tag', -, ins, inputs, -⟩ := msg
    have ins' := ins.len
    rw [BitVec.add_assoc] at ins'
    generalize at_c : a + BitVec.ofNat 64 (8 * (i + 1)) = c at *
    dsimp only [Given.data] at first first' first'' tag tag' inputs ins'
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run 0x16e
    let w : List (Word × Nat) := [(u 2 + 18446744073709551008#64, 192),
      (u 2 + 18446744073709551528#64, 40)]
    refine leads_name (fun last => CoinCode G.p last ∧ Changes w heap last ∧
      NeedKept u v b a height txs.length cap p last ∧
      NeedLoop (u 2) a txs.length i (slots txs[i + 1]).length
        (readLE last (u 2 + 18446744073709551176#64) 8).toNat
        (readLE last (u 2 + 18446744073709551552#64) 8) last)
      ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, by region, ?_, ?_⟩ ?_
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    · refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
      pick_goal 5
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      all_goals simp only [readMemory, at_c]
    clear jumps reads sigs scripts merkle sizes sanity code
    intro last ⟨code, stores, kept, loop⟩
    have same := mine.same (by region) stores
    have same' := pool.same (by region) stores
    have same'' := other.same (by region) stores _ (.head _)
    have wide : Changes (needWrites (u 2) ++ (hs ++ (ms ++ [(d, 36 * room)]))) heap last :=
      stores.mono (by simp [w])
    obtain ⟨now, pools⟩ := now.commit (pool.join (mine.join other)) wide
    have other := pools.split.2.split.2
    refine leads_needInputs (N := N) (L := L) lib gl places_ rows at_bs small few low (by omega)
      deep frame args view block away' inputs few' most (slots txs[i + 1]).length 0 _ last hs new
      d _ room n _ t l (Nat.zero_add _)
      ⟨code, now, pools.split.1, pools.split.2.split.1, other, far, off,
        coins.same lib.maps same', ⟨f, places_.same map same, at_f⟩,
        fun s mem => (fresh s mem).last (pools.split.1.held s mem)⟩ kept
      (list.same same'' (other.held _ (.head _))) loop (by omega) (by omega) ?_ ?_ ?_ ?_
      fun q heap hs new d y' room j' x eq' state kept list loop le regs => ?_
    · constructor <;> try first | assumption | simp only [↓readPut]
      exact fun _ => by simp only [at_c]
    · simp only [↓readPut]
    · simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
    · simp only [↓readPut]
    have fold : ((slots txs[i + 1]).drop 0).map (·.input.prevout) = txs[i + 1].body.spends := by
      rw [List.drop_zero, TxBody.spends, ← slots_inputs, List.map_map]
      rfl
    rw [fold] at eq'
    have needs : CoinTable.needs txs height ((txs[i + 1], i) :: txs.tail.zipIdx.drop (i + 1))
        (t, l) = CoinTable.needs txs height (txs.tail.zipIdx.drop (i + 1)) x := by
      rw [eq']
      rfl
    rw [needs] at done
    have most := loop.most
    have code := state.code.coins
    obtain ⟨top, thread, room_, place, most'', data, index, count⟩ := regs
    have step : BitVec.ofNat 64 (8 * (i + 1)) + 8#64 = BitVec.ofNat 64 (8 * (i + 1 + 1)) := by
      rw [Nat.mul_succ 8 (i + 1), BitVec.ofNat_add]
    have step' : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add ..).symm
    rw [Nat.add_mul, ← Nat.add_assoc] at done
    rw [← Nat.add_assoc] at bound' done
    go_run 0x130
    refine ih (i + 1) _ heap hs new d room _ x.1 x.2 (by omega) state kept list most bound
      (by omega) ?_ fun q heap hs new d room x' eq' state kept list le' => done q heap hs new d room
        x' eq' state kept list (by omega)
    constructor <;> try first | assumption | simp only [↓readPut]
    exact fun lt => by rw [place (by omega), BitVec.add_assoc, step]

end BtcLean.Impl.ISA.RV64.Chain
