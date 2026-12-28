import BtcLean.Impl.ISA.BlockRules.CoinRepeats
import BtcLean.Impl.ISA.X86.Chain.BtcdRepeatPush

/-!
  # The outpoints of all transactions in btcd's checkBIP0030 on x86-64

  Checked claims:
  * `leads_repeatEach`: `checkBIP0030` collects the outpoints of all outputs of a block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BoxAt CoinMapView Given Pointers copy_halves same_trans)
open BtcLean.Impl.ISA.RV64.Chain (Bounded NeedAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word}
  {n depth k N room i j cost cost' D : ℕ} {p a c d x v b : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ cs ks new ws : List (Word × Nat)} {t : CoinTable} {l : List OutPoint}
  {m₀ heap last start : Memory} {fs : Word}

/-- Collecting the outpoints takes at most this much from the heap. The array has at most `N` of
them. -/
def repeatEachCost (G : Program) (N : Nat) : List Tx → Nat
  | [] => 0
  | tx :: txs => idCost G tx + tx.body.outputs.val.length * (G.fee + 144 * N) +
      repeatEachCost G N txs

/-- The registers at the head of the loop over the transactions. -/
structure RepeatHead (a d : Word) (count len room i : Nat) (q : Nat → Word) : Prop where
  /-- The transactions. -/
  list : q 0 = a
  /-- The number of the transaction. -/
  index : q 1 = BitVec.ofNat 64 i
  /-- The number of outpoints in the array. -/
  len : q 2 = BitVec.ofNat 64 len
  /-- The number of transactions. -/
  count : q 3 = BitVec.ofNat 64 count
  /-- The array. -/
  data : q 6 = d
  /-- The capacity. -/
  cap : q 7 = BitVec.ofNat 64 room

/-- The function has written to its frame. -/
theorem RepeatState.step (lib : CoinRuntime G V)
    (state : RepeatState G S V ⟨x, ws, cost', start⟩ x v b depth new k p bs txs hs₀ hs cs
      [(d, 36 * room)] n t m₀ heap)
    (array : NeedAt G.base ⟨x, ws, cost', start⟩ d room l heap) (code : ConnectCode G last)
    (stores : Changes [(x + 18446744073709551288#64, 328)] heap last) :
    RepeatState G S V ⟨x, ws, cost', start⟩ x v b depth new k p bs txs hs₀ hs cs
      [(d, 36 * room)] n t m₀ last ∧ NeedAt G.base ⟨x, ws, cost', start⟩ d room l last := by
  obtain ⟨-, now, pool, cache, other, far, off, coins, older, fresh⟩ := state
  have still := (pool.join (cache.join other)).same (w := repeatWrites x) (by region)
    (stores.mono (by simp [repeatWrites]))
  obtain ⟨now, pools⟩ := now.commit (pool.join (cache.join other))
    (stores.mono (by simp [repeatWrites]))
  have other := pools.split.2.split.2
  exact ⟨⟨code, now, pools.split.1, pools.split.2.split.1, other, far, off,
    coins.same lib.maps fun s mem => still s (List.mem_append_left _ mem),
    fun s mem => same_trans (older s mem) (still s (List.mem_append_right _
      (List.mem_append_left _ mem))), fun s mem => (fresh s mem).last (pools.split.1.held s mem)⟩,
    array.same (still _ (List.mem_append_right _ (List.mem_append_right _ (.head _))))
      (other.held _ (.head _))⟩

set_option maxRecDepth 65536 in
/-- The loop collects the outpoints from the transaction with the number `i` on. -/
theorem leads_repeatEach {post : State → Prop} (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (rows : Pointers G.base S (BoxAt G.base S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, Bounded tx) (few : txs.length < 2 ^ 31) (most : N < 2 ^ 24)
    (deep : G.deep + 248 ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 7, 8), (u 0 + 184#64, 8)] D cost)
    (big : 328 ≤ D) (rest : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (hs new : List (Word × Nat))
      (l : List OutPoint) (d : Word) (room : Nat), i + rest = txs.length →
      l.length + (createdBy (txs.drop i)).length ≤ N →
    Midway G 320 u start q heap →
    RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new
      (k + repeatEachCost G N (txs.drop i)) p bs txs hs₀ hs cs [(d, 36 * room)] n t m₀ heap →
    RepeatKept u p c heap → NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l heap →
    readLE heap (u 4 + 18446744073709551512#64) 8 = BitVec.ofNat 64 txs.length →
    readLE heap (u 4 + 18446744073709551536#64) 8 = a →
    RepeatHead a d txs.length l.length room i q →
    (∀ q g heap hs new d room l', l' = l ++ createdBy (txs.drop i) →
      RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new k p bs txs hs₀ hs cs
        [(d, 36 * room)] n t m₀ heap →
      Midway G 320 u start q heap → RepeatKept u p c heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l' heap →
      readLE heap (u 4 + 18446744073709551480#64) 8 = BitVec.ofNat 64 l'.length →
      readLE heap (u 4 + 18446744073709551528#64) 8 = d →
      q 2 = BitVec.ofNat 64 l'.length → q 6 = d → q 7 = BitVec.ofNat 64 room →
      Leads G.p G.lib ⟨0x7cbd3b#64, q, g, heap, fs⟩ post) →
    Leads G.p G.lib ⟨0x7cbc12#64, q, g, heap, fs⟩ post := by
  induction rest with
  | zero =>
    intro i q g heap hs new l d room eq le mid state kept array size list regs done
    obtain rfl : i = txs.length := by omega
    have whole := state
    obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, -⟩ := state
    obtain ⟨at0, at1, at2, at3, at6, at7⟩ := regs
    have kept' := kept
    obtain ⟨chain, view, map, cached⟩ := kept
    have ready' := ready
    xgo_resume 320
    xgo_run
    rw [ite_eq_left (Int.le_refl _)]
    obtain ⟨state, array⟩ := whole.step lib array (last := Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 heap (u 4 + 18446744073709551528#64) d)
        (u 4 + 18446744073709551480#64) (BitVec.ofNat 64 l.length))
      ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ (by region)
    refine done _ _ _ hs new d room l (by rw [List.drop_length]; simp [createdBy])
      (by simpa [repeatEachCost] using state) (by xgo_midway) ?_ array ?_ ?_ ?_ ?_ ?_
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    all_goals first | exact at2 | exact at6 | exact at7 | simp only [readMemory]
  | succ rest ih =>
    intro i q g heap hs new l d room eq le mid state kept array size list regs done
    have lt : i < txs.length := by omega
    have bound := small _ (List.getElem_mem lt)
    obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, cache, other, far, off,
      coins, older, fresh⟩ := state
    have kept' := kept
    obtain ⟨chain, view, map, cached⟩ := kept
    obtain ⟨at0, at1, at2, at3, at6, at7⟩ := regs
    obtain ⟨shown, own', box⟩ := rows.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    delta repeatWrites repeatHolds at *
    have ready' := ready
    xgo_resume 320
    have here := at_bs i lt
    have drops : createdBy (txs.drop i) = txs[i].body.creates.map Prod.fst ++
        createdBy (txs.drop (i + 1)) := by
      rw [List.drop_eq_getElem_cons lt]
      rfl
    have cost₁ : repeatEachCost G N (txs.drop i) = idCost G txs[i] +
        txs[i].body.outputs.val.length * (G.fee + 144 * N) +
          repeatEachCost G N (txs.drop (i + 1)) := by
      rw [List.drop_eq_getElem_cons lt, repeatEachCost]
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run
    simp only [index_eight] at sigs scripts merkle sizes code connect ⊢
    refine leads_coinId (i := i) (tx := txs[i]) lib.maps now pool (cache.join other) far coins
      lib.rt lib.msg gl.types gl.types' merkle sizes ?_ (List.getElem?_eq_getElem lt) bound.1 ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ ?_ (by rw [cost₁]; omega) ?_ ?onward
    case onward =>
      xgo_next y mid ⟨others, bytes, ⟨hs', coins, pool, far, more, mem⟩, shown', value⟩
      have state : RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new
          (k + repeatEachCost G N (txs.drop (i + 1)) +
            txs[i].body.outputs.val.length * (G.fee + 144 * N)) p bs txs hs₀ hs' cs
          [(d, 36 * room)] n t m₀ mid :=
        ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now.cheaper (by omega), pool,
          others.split.1, others.split.2, far, off, coins,
          fun s mem => same_trans (older s mem) (bytes s (List.mem_append_left _ mem)),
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
      replace msg : Shown (reads G.p) 8 _ := msg
      replace body : Shown (reads G.p) 8 _ := body
      dsimp only [Given.data] at msg msg' body body' outs
      xgo_run 384
      refine leads_name (fun last => ConnectCode G last ∧
        Changes [(u 4 + 18446744073709551288#64, 328)] mid last ∧ RepeatKept u p c last ∧
        RepeatBody (u 4) a txs.length i txs[i] last ∧
        readLE last (u 4 + 18446744073709551608#64) 8 = u 5)
        ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, by region, ⟨?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?txid⟩, ?_⟩ ?loop
      case txid =>
        intro k lt
        have read := fun last (h : Copy mid last (u 4 + 18446744073709551364#64) (y 0) 32) =>
          (h k (by simpa using lt)).trans (value k lt)
        refine read _ ?_
        copy_halves 8
      case loop =>
        clear sigs scripts merkle sizes code connect
        intro last ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, stores, kept, body, saved'⟩
        have back' : readLE last (u 4) 8 = readLE start (u 4) 8 := by simp only [readMemory]
        obtain ⟨state, array⟩ := state.step lib array (last := last)
          ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ stores
        rw [drops, List.length_append, List.length_map] at le
        have number : txs[i].body.creates.length = txs[i].body.outputs.val.length := by
          simp [TxBody.creates]
        refine leads_repeatOuts (N := N) (a := a) (i := i) (tx := txs[i]) (p := p) (c := c) lib gl
          (by omega) ready' big most bound.2.2.1 txs[i].body.outputs.val.length 0 _ _ last l d room
          (Nat.zero_add _) (by omega) (by xgo_midway) state kept body array ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          fun q g heap d room l' eq' state mid kept body array at3 at6 at7 => ?after
        case after =>
          clear sigs scripts merkle sizes code connect
          have code := state.code.connect
          have kept' := kept
          obtain ⟨-, -, -, -⟩ := kept
          obtain ⟨index, size, list, -, -⟩ := body
          xgo_resume 320
          xgo_run 178
          rw [List.drop_zero] at eq'
          refine ih (i + 1) _ _ heap hs' new l' d room (by omega)
            (by rw [eq', List.length_append, List.length_map]; omega) (by xgo_midway) state kept'
            array size list ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            fun q g heap hs new d room l'' eq'' => done q g heap hs new d room l'' ?_
          case refine_7 => rw [eq'', eq', drops, List.append_assoc]
          all_goals simp only [↓readPut]
          exact (BitVec.ofNat_add i 1).symm
        all_goals simp only [↓readPut]
      all_goals simp only [readMemory]
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
