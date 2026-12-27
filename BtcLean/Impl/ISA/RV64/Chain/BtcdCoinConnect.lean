import BtcLean.Impl.ISA.BlockRules.CoinBlock
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectParts

/-!
  # Connecting a transaction to a coin view of btcd on RV64

  Checked claims:
  * `leads_coinConnect`: `(*UtxoViewpoint).connectTransaction` spends the inputs and adds the
    outputs, or it returns an error because an entry is missing.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {n height : Nat} {p : Word} {hs zs : List (Word × Nat)} {i e : Nat} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {l : List Coin}

/-- The result of a function that connects transactions. The view has at most `N` keys now, and
the pointer `h` gives the slice of spent coins. The result has no view if an entry is missing. -/
def ConnectResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs zs : List (Word × Nat)) (h : Word) (N : Nat)
    (l : List Coin) (e : Nat) (out : Option (CoinTable × List Coin)) (q : Nat → Word)
    (heap : Memory) : Prop :=
  ∃ hs' t' l', BlockCoins G S V heap p bs txs hs' t' N ∧ SpentAt G S heap h zs l' e ∧
    (∀ s ∈ hs', Fresh G m heap hs s) ∧ (∀ s ∈ hs', Away s zs) ∧
    match out with
    | none => q 10 ≠ 0#64
    | some (a, b) => q 10 = 0#64 ∧ q 11 = 0#64 ∧ t' = a ∧ l' = l ++ b

/-- A transaction takes at most this much from the heap. The view has at most `n` keys. -/
def connectTxCost (G : Program) (V : CoinMapView) (tx : Tx) (n : Nat) : Nat :=
  3 * G.fee + (idCost G tx + addCost G V tx.body.outputs.val.length n)

/-- The coins of a transaction that is not a coinbase are those of its inputs. -/
theorem spentBy_slots (not : ¬tx.Coinbase) :
    spentBy tx = (slots tx).map (·.input.prevout) := by
  rw [spentBy, ite_eq_right not, TxBody.spends, ← slots_inputs, List.map_map]
  rfl

set_option maxRecDepth 65536 in
/-- The view is at X10, the btcutil.Tx is at X11, and X12 has the height. X13 points to the slice
of spent coins or is nil. -/
theorem leads_coinConnect (lib : CoinRuntime G V) (gl : CoinInputs G S) (code : CoinCode G.p m)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] ([(r 10, 8)] ++ (hs ++ zs)) (G.deep + 768)
      (connectTxCost G V tx n))
    (able : ∀ s ∈ hs ++ zs, Able G S s) (apart : ∀ s ∈ hs ++ zs, Away s [(r 10, 8)])
    (far : ∀ s ∈ hs, Away s zs) (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32))
    (view : Shown G.p.readable 8 (r 10, 8)) (map : readLE m (r 10) 8 = p)
    (coins : BlockCoins G S V m p bs txs hs t n)
    (spent : SpentAt G S m (r 13) zs l ((spentBy tx).length + e))
    (one : bs[i]? = some (r 11)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (at_ : r 12 = BitVec.ofNat 64 height) (low : height < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64CoinConnectBase, r, m⟩
      (Returned G ⟨btcdRV64CoinConnectBase, r, m⟩ ([(r 2 + 8#64, 32)] ++ (hs ++ zs))
        (connectTxCost G V tx n) (ConnectResult G S V m p bs txs hs zs (r 13)
          (n + tx.body.outputs.val.length) l e (t.connectTx? height tx))) := by
  have pool := ready.pool able apart (n := 184) (by omega) rfl
  have ready' := ready.known
  have box := coins.box one two
  have msg := box.msg
  have head := box.shown
  have head' := box.own
  have body := msg.shown
  have body' := msg.own
  have ins := msg.inputs
  have count := msg.ins.len
  simp only [BitVec.add_assoc, addLiterals] at count
  clear ready able apart
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 184
  replace now := now.widen (hs := hs ++ zs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run 0x36
  refine leads_name (fun mid => SpendState G S V _ (r 2) (r 10) (G.deep + 584) [] _ p bs txs hs zs
    (r 13) n t l ((spentBy tx).length + e) mid ∧
    readLE mid (r 2 + 18446744073709551432#64) 8 = r 1 ∧ readLE mid (r 2 + 8#64) 8 = r 10 ∧
    readLE mid (r 2 + 16#64) 8 = r 11 ∧ readLE mid (r 2 + 24#64) 4 = BitVec.ofNat 64 height ∧
    readLE mid (r 2 + 32#64) 8 = r 13 ∧ readLE mid (r 10) 8 = p)
    ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now.stores ?_,
      pool.stores now.able ?_, coins.same lib.maps ?_, spent.same ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  case refine_11 =>
    clear now pool coins spent jumps reads sigs scripts merkle sizes sanity code map
    intro mid ⟨⟨code, now, pool, coins, spent⟩, back, saved, saved', at_, list, map⟩
    refine leads_meet_keep now pool (leads_connectCoinbase (x := r 2) (v := r 10) (b := r 11)
      (y := r 13) (height := height) lib.blocks gl.gl code.jumps code.coins now pool (by omega)
      frame args box low ?_ ?_ ?_ ?_ ?_ ?_ saved saved' at_ list) ?_
    case refine_7 =>
      intro q heap ⟨top, thread', flag, at10, at11, at12, at13⟩ now still spares pool bytes frozen
      replace coins := coins.same lib.maps fun s mem => bytes s (List.mem_append_left _ mem)
      replace spent := spent.same fun s mem => bytes s (List.mem_append_right _ mem)
      replace code := code.frozen frozen
      clear bytes
      have code' := code.coins
      have skirts := now.skirts
      have back' : readLE heap (r 2 + 18446744073709551432#64) 8 = r 1 := by
        simp only [readMemory]
      by_cases first : tx.Coinbase
      · rw [ite_eq_left first] at flag
        go_run 0xb0
        have none : spentBy tx = [] := ite_eq_left first
        refine leads_connectPut lib gl (.inl rfl) ⟨code, now, pool, coins, spent⟩ far one two small
          few short low link thread (by omega) (Nat.le_add_left _ _) frame view away ?_ ?_ ?_ ?_ ?_
          back' (by simp only [readMemory]) fun q last hs' zero zero' coins spent fresh far' _ =>
            ⟨hs', _, _, coins, spent.fewer (Nat.le_add_left _ _), fresh, far', ?_⟩
        case refine_6 =>
          rw [CoinTable.connectTx?, none, ite_eq_left (fun _ mem => nomatch mem)]
          exact ⟨zero, zero', rfl, (List.append_nil _).symm⟩
        all_goals simp only [↓readPut]
      · rw [ite_eq_right first] at flag
        have eq := spentBy_slots first
        have number : (spentBy tx).length = (slots tx).length := by rw [eq, List.length_map]
        have every : (∀ o ∈ spentBy tx, (t.entry o).isSome) ↔
            ∀ x ∈ slots tx, (t.entry x.input.prevout).isSome := by simp [eq]
        go_run 0xd8
        rw [number] at spent
        have stores : Changes [(r 2 + 18446744073709551432#64, 184)] heap (Btcd.RiscV.storeLE 8 heap
          (r 2 + 18446744073709551520#64) (BitVec.ofNat 64 (slots tx).length)) := by region
        have same := pool.same (by region) stores
        refine leads_spendEach lib gl ins (by rwa [slots_length]) low link thread (by omega)
          (Nat.le_add_right _ _) frame args view away (by region) far (slots tx).length 0 _ _ t l
          (Nat.zero_add _) ⟨code, now.stores (by region), pool.stores now.able (by region),
            coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem),
            spent.same fun s mem => same s (List.mem_append_right _ mem)⟩
          ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
        case refine_17 =>
          intro v heap all state slots
          rw [List.drop_zero] at all state
          rw [← eq] at state
          refine leads_connectPut lib gl (.inr rfl) state far one two small few short low link
            thread (by omega) (Nat.le_add_left _ _) frame view away slots.top
            (slots.thread.trans thread) slots.at10 slots.at11 slots.at12 slots.back slots.map
            fun q last hs' zero zero' coins spent fresh far' _ =>
              ⟨hs', _, _, coins, spent, fresh, far', ?_⟩
          rw [CoinTable.connectTx?, ite_eq_left (every.mpr all)]
          exact ⟨zero, zero', rfl, rfl⟩
        case refine_18 =>
          intro v last t' l' no some pool coins spent
          rw [List.drop_zero] at no
          refine ⟨hs, t', l', coins.grow lib.maps (Nat.le_add_right _ _), spent,
            pool.split.1.fresh m, far, ?_⟩
          rw [CoinTable.connectTx?, ite_eq_right (every.not.mpr no)]
          exact some
        all_goals first | simp only [↓readPut] | simp only [readMemory]
        · exact thread.symm
        · rw [Nat.mul_zero, BitVec.add_zero]
    all_goals simp only [↓readPut]
  case refine_3 =>
    refine fun s mem => pool.same (w := [(r 2 + 18446744073709551432#64, 184),
      (r 2 + 8#64, 32)]) ?_ ?_ s (List.mem_append_left _ mem) <;> go_side
  case refine_4 =>
    refine fun s mem => pool.same (w := [(r 2 + 18446744073709551432#64, 184),
      (r 2 + 8#64, 32)]) ?_ ?_ s (List.mem_append_right _ mem) <;> go_side
  case refine_8 =>
    simp only [readMemory]
    exact height_stored low
  all_goals first | simp only [readMemory] | go_side

end BtcLean.Impl.ISA.RV64.Chain
