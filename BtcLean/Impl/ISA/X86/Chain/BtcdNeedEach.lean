import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedEach
import BtcLean.Impl.ISA.X86.Chain.BtcdNeedInputs

/-!
  # The transactions of a block in btcd's findInputsToFetch on x86-64

  Checked claims:
  * `leads_needEach`: `findInputsToFetch` looks at the transactions after the coinbase.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BoxAt CoinMapView Given PlaceView Pointers)
open BtcLean.Impl.ISA.RV64.Chain (Bounded NeedAt inCount outCount)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {u : Nat → Word}
  {height cost cost' D : Nat} {p a v b : Word} {bs : List Word} {txs : List Tx}
  {hs₀ ms ws : List (Word × Nat)} {depth k cap N L : Nat} {start : Memory} {fs : Word}

/-- The place of the transaction with the number `i + 1`. -/
theorem later_place (a : Word) (i : Nat) :
    a + (8#64 + BitVec.ofNat 64 i <<< 3) = a + BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [index_eight, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm 8#64]

set_option maxRecDepth 65536 in
/-- The loop looks at the transactions from the number `i + 1` on. -/
theorem leads_needEach {post : State → Prop} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (places_ : PlaceLibrary G M)
    (rows : Pointers G.base S (BoxAt G.base S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, Bounded tx) (few : txs.length < 2 ^ 31) (low : height < 2 ^ 31)
    (deep : G.deep + 632 ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 16)] [(v, 8), (b + 64#64, 4)] D cost) (big : 608 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 16)) (view : Shown (reads G.p) 8 (v, 8))
    (block : Shown (reads G.p) 8 (b, 104)) (most : L < 2 ^ 24) (rest : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (hs new : List (Word × Nat)) (d : Word)
      (room n : Nat) (t : CoinTable) (l : List OutPoint),
      i + rest + 1 = txs.length →
    NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new
      (k + inCount (txs.tail.drop i) * needCost G V txs N L) p bs txs hs₀ hs ms
      [(d, 36 * room)] n t (places txs) txs.length heap →
    Midway G 600 u start q heap → NeedKept u v b a height txs.length cap p heap →
    NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l heap →
    readLE heap (u 4 + 18446744073709551184#64) 8 = BitVec.ofNat 64 (txs.length - 1) →
    (1 < txs.length → readLE heap (u 4 + 18446744073709551552#64) 8 = a + 8#64) →
    n + inCount (txs.tail.drop i) * outCount txs ≤ N →
    l.length + inCount (txs.tail.drop i) ≤ L →
    NeedRegs a d txs.length i room l.length q →
    (∀ q g heap hs new d room x,
      x = CoinTable.needs txs height (txs.tail.zipIdx.drop i) (t, l) →
      NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new k p bs txs hs₀ hs ms
        [(d, 36 * room)] (n + inCount (txs.tail.drop i) * outCount txs) x.1 (places txs)
        txs.length heap →
      Midway G 600 u start q heap → NeedKept u v b a height txs.length cap p heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room x.2 heap →
      x.2.length ≤ l.length + inCount (txs.tail.drop i) → q 0 = d →
      q 2 = BitVec.ofNat 64 room → q 9 = BitVec.ofNat 64 x.2.length →
      Leads G.p G.lib ⟨0x7c83c5#64, q, g, heap, fs⟩ post) →
    Leads G.p G.lib ⟨0x7c81d2#64, q, g, heap, fs⟩ post := by
  induction rest with
  | zero =>
    intro i q g heap hs new d room n t l eq state mid kept list most' slot bound bound' regs done
    have code := state.code.coins
    have at3 := regs.index
    have at8 := regs.most
    have none : txs.tail.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    have none' : txs.tail.zipIdx.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [none] at done state
    rw [none'] at done
    xgo_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    refine done _ _ _ hs new d room (t, l) rfl ?_ mid kept list (Nat.le_add_right _ _) regs.data
      regs.room regs.count
    simpa [inCount] using state
  | succ rest ih =>
    intro i q g heap hs new d room n t l eq state mid kept list most' slot bound bound' regs done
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
    obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, mine, other, far, off, coins,
      ⟨f, map, at_f⟩, fresh⟩ := state
    obtain ⟨saved₁, saved₂, list', count', room', map', at_b⟩ := kept
    obtain ⟨index, most'', place, data, room_, count⟩ := regs
    replace place := place (by omega)
    replace slot := slot (by omega)
    delta needWrites needHolds at *
    have ready' := ready
    xgo_resume 600
    obtain ⟨first, first', first'', -⟩ := box
    obtain ⟨tag, tag', -, ins, inputs, -⟩ := msg
    have ins' := ins.len
    rw [BitVec.add_assoc] at ins'
    replace shown : Shown (reads G.p) 8 _ := shown
    have shown' : Shown (reads G.p) 8 (a + (8#64 + BitVec.ofNat 64 i <<< 3), 8) := by
      rwa [later_place]
    replace first : Shown (reads G.p) 8 _ := first
    replace tag : Shown (reads G.p) 8 _ := tag
    generalize at_c : a + BitVec.ofNat 64 (8 * (i + 1)) = c at *
    dsimp only [Given.data] at first first' first'' tag tag' inputs ins'
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 391
    simp only [later_place, at_c]
    xgo_run 493
    generalize at_z : readLE S.start (readLE S.start (readLE S.start c 8) 8 + 8#64) 8 = z at *
    refine leads_name (fun last => CoinCode G last ∧
      Changes [(u 4 + 18446744073709551008#64, 184), (u 4 + 18446744073709551520#64, 40)] heap
        last ∧ NeedKept u v b a height txs.length cap p last ∧
      NeedLoop (u 4) a z txs.length i (slots txs[i + 1]).length
        (readLE last (u 4 + 18446744073709551168#64) 8).toNat last ∧
      readLE last (u 4) 8 = readLE start (u 4) 8 ∧
      readLE last (u 4 + 18446744073709551608#64) 8 = u 5)
      ⟨⟨sigs, scripts, merkle, sizes, code⟩, by region, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?loose, ?_⟩, ?_, ?_⟩ ?onward
    case loose => rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    case onward =>
      clear sigs scripts merkle sizes code
      intro last ⟨code, stores, kept, loop, back, saved⟩
      have same := mine.same (by region) stores
      have same' := pool.same (by region) stores
      have same'' := other.same (by region) stores _ (.head _)
      have wide : Changes (needWrites (u 4) ++ (hs ++ (ms ++ [(d, 36 * room)]))) heap last :=
        stores.mono (by simp)
      obtain ⟨now, pools⟩ := now.commit (pool.join (mine.join other)) wide
      have other := pools.split.2.split.2
      refine leads_needInputs (N := N) (L := L) lib gl places_ rows at_bs small few low (by omega)
        deep ready' big args view block inputs few' most (slots txs[i + 1]).length 0 _ _ last hs new
        d room n _ t l (Nat.zero_add _)
        ⟨code, now, pools.split.1, pools.split.2.split.1, other, far, off,
          coins.same lib.maps same', ⟨f, places_.same map same, at_f⟩,
          fun s mem => (fresh s mem).last (pools.split.1.held s mem)⟩ (by xgo_midway) kept
        (list.same same'' (other.held _ (.head _))) loop (by omega) (by omega)
        ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_
        fun q g heap hs new d room j' x eq' state mid kept list loop le regs => ?after
      case after =>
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
        have slot := loop.place
        have code := state.code.coins
        obtain ⟨index, most'', place, data, room_, count⟩ := regs
        rw [Nat.add_mul, ← Nat.add_assoc] at done
        rw [← Nat.add_assoc] at bound' done
        clear back saved stores
        xgo_resume 600
        xgo_run 370
        refine ih (i + 1) _ _ heap hs new d room _ x.1 x.2 (by omega) state (by xgo_midway) kept
          list most (fun _ => slot) bound (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          fun q g heap hs new d room x' eq' state mid kept list le' => done q g heap hs new d room
            x' eq' state mid kept list (by omega)
        all_goals simp only [↓readPut]
        · exact (BitVec.ofNat_add ..).symm
        all_goals assumption
      all_goals simp only [↓readPut]
    all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
