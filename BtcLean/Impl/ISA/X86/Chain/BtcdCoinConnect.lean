import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinConnect
import BtcLean.Impl.ISA.BlockRules.CoinBlock
import BtcLean.Impl.ISA.X86.Chain.BtcdConnectParts

/-!
  # Connecting a transaction to a coin view of btcd on x86-64

  Checked claims:
  * `leads_coinConnect`: `(*UtxoViewpoint).connectTransaction` spends the inputs and adds the
    outputs, or it returns an error because an entry is missing.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able BlockCoins CoinMapView Fresh Given SpentAt)
open BtcLean.Impl.ISA.RV64.Chain (coinbase_slots height_stored null_parts spentBy_slots)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {n height : Nat} {p : Word} {hs zs : List (Word × Nat)} {i e : Nat} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {l : List Coin}
  {g : Flags} {fs : Word}

/-- The result of a function that connects transactions. The view has at most `N` keys now, and
the pointer `h` gives the slice of spent coins. The result has no view if an entry is missing. -/
def ConnectResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs zs : List (Word × Nat)) (h : Word) (N : Nat)
    (l : List Coin) (e : Nat) (out : Option (CoinTable × List Coin)) (q : Nat → Word)
    (heap : Memory) : Prop :=
  ∃ hs' t' l', BlockCoins G.base S V heap p bs txs hs' t' N ∧ SpentAt G.base S heap h zs l' e ∧
    (∀ s ∈ hs', Fresh G.base m heap hs s) ∧ (∀ s ∈ hs', Away s zs) ∧
    match out with
    | none => q 0 ≠ 0#64
    | some (a, b) => q 0 = 0#64 ∧ q 3 = 0#64 ∧ t' = a ∧ l' = l ++ b

/-- A transaction takes at most this much from the heap. The view has at most `n` keys. -/
def connectTxCost (G : Program) (V : CoinMapView) (tx : Tx) (n : Nat) : Nat :=
  3 * G.fee + (idCost G tx + addCost G V tx.body.outputs.val.length n)

set_option maxRecDepth 65536 in
/-- The view is at RAX, the btcutil.Tx is at RBX, and RCX has the height. RDI points to the slice
of spent coins or is nil. -/
theorem leads_coinConnect (lib : CoinRuntime G V) (gl : CoinInputs G S) (code : CoinCode G m)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] ([(r 0, 8)] ++ (hs ++ zs)) (G.deep + 816)
      (connectTxCost G V tx n))
    (able : ∀ s ∈ hs ++ zs, Able G.base S s)
    (apart : ∀ s ∈ hs ++ zs, Away s [(r 4, 8), (r 0, 8)])
    (far : ∀ s ∈ hs, Away s zs) (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32))
    (view : Shown (reads G.p) 8 (r 0, 8)) (map : readLE m (r 0) 8 = p)
    (coins : BlockCoins G.base S V m p bs txs hs t n)
    (spent : SpentAt G.base S m (r 7) zs l ((spentBy tx).length + e))
    (one : bs[i]? = some (r 3)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (at_ : r 1 = BitVec.ofNat 64 height) (low : height < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64CoinConnectBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CoinConnectBase, r, g, m, fs⟩ ([(r 4 + 8#64, 32)] ++ (hs ++ zs))
        (connectTxCost G V tx n) (ConnectResult G S V m p bs txs hs zs (r 7)
          (n + tx.body.outputs.val.length) l e (t.connectTx? height tx))) := by
  have pool := ready.pool able apart (n := 184) (by omega) rfl
  have ready' := ready.known
  have box := coins.box one two
  have msg := box.msg
  have head : Shown (reads G.p) 8 _ := box.shown
  have head' := box.own
  have body : Shown (reads G.p) 8 _ := msg.shown
  have body' := msg.own
  have rows := msg.inputs
  have count := msg.ins.len
  have lt := msg.ins.small
  simp only [BitVec.add_assoc, addLiterals] at count
  clear ready able apart
  obtain ⟨sigs, scripts, merkle, sizes, code⟩ := code
  xgo_start 176
  replace now := now.widen (hs := hs ++ zs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run 57
  refine leads_name (fun mid => SpendState G S V _ (r 4) (r 0) (G.deep + 632) [] _ p bs txs hs zs
    (r 7) n t l ((spentBy tx).length + e) mid ∧ readLE mid (r 4) 8 = readLE m (r 4) 8 ∧
    readLE mid (r 4 + 18446744073709551608#64) 8 = r 5 ∧ readLE mid (r 4 + 8#64) 8 = r 0 ∧
    readLE mid (r 4 + 16#64) 8 = r 3 ∧ readLE mid (r 4 + 24#64) 4 = BitVec.ofNat 64 height ∧
    readLE mid (r 4 + 32#64) 8 = r 7 ∧ readLE mid (r 0) 8 = p)
    ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, now.stores ?_, pool.stores now.able ?_,
      coins.same lib.maps ?view, spent.same ?list⟩, ?_, ?_, ?_, ?_, ?high, ?_, ?_⟩ ?onward
  case onward =>
    clear now pool coins spent sigs scripts merkle sizes code map
    intro mid ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, coins, spent⟩, back, base, saved,
      saved', at_, list, map⟩
    have still := now.world.still
    have keep := height_low low
    xgo_join pool 0x7bfc80 [2 ↦ if tx.Coinbase then 1#64 else 0#64, 0 ↦ r 0, 3 ↦ r 3,
      1 ↦ BitVec.ofNat 64 height, 7 ↦ r 7] with q heap
    · have len := box.msg.ins.len
      simp only [BitVec.add_assoc, addLiterals] at len
      have tell := coinbase_slots tx
      generalize slots tx = xs at *
      have single : BitVec.ofNat 64 xs.length = 1#64 ↔ xs.length = 1 := by
        rw [← BitVec.toNat_inj]
        simp only [BitVec.toNat_ofNat]
        omega
      xgo_run
      refine leads_branch (fun one => ?_) fun more => ?_
      · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (single.mp one)
        obtain ⟨shown', inside, one, rest⟩ := rows
        have vout := one.index
        have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
        replace shown' : Shown (reads G.p) 8 _ := shown'
        have shownx : Shown (reads G.p) 8 _ := one.shown
        have ownx := one.own
        xgo_run
        simp only [last_index]
        refine leads_branch (fun last => ?_) fun other => ?_
        · xgo_run
          xgo_keep pool lib.blocks.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q
            heap eq
          · rw [bytes]
          · exact one.hash
          · exact gl.gl.zeroHash
          · rw [bytes, List.length_replicate]
          by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
          · rw [ite_eq_left zero] at eq
            rw [ite_eq_left (tell.mpr ⟨x, rfl, (null_parts _).mpr ⟨last, zero⟩⟩)]
            xgo_run
            rw [ite_eq_left (by rw [flip_byte, eq]; decide)]
            xgo_run 160
            xgo_joined_call pool
          · rw [ite_eq_right zero] at eq
            rw [ite_eq_right (tell.not.mpr (by
              rintro ⟨y, eq', null⟩
              cases eq'
              exact zero ((null_parts _).mp null).2))]
            xgo_run
            rw [ite_eq_right (by rw [flip_byte, eq]; decide)]
            xgo_run 160
            xgo_joined_call pool
        · rw [ite_eq_right (tell.not.mpr (by simp [null_parts, other]))]
          xgo_run 160
          xgo_joined pool
      · rw [ite_eq_right (tell.not.mpr (by
          rintro ⟨y, rfl, -⟩
          exact more (single.mpr rfl)))]
        xgo_run 160
        xgo_joined pool
    replace coins := coins.same lib.maps fun s mem => bytes s (List.mem_append_left _ mem)
    replace spent := spent.same fun s mem => bytes s (List.mem_append_right _ mem)
    clear bytes
    have code' : CoinCode G heap := ⟨sigs, scripts, merkle, sizes, code⟩
    have state : SpendState G S V _ (r 4) (r 0) (G.deep + 632) [] _ p bs txs hs zs (r 7) n t l
      ((spentBy tx).length + e) heap := ⟨code', now, pool, coins, spent⟩
    by_cases first : tx.Coinbase
    · rw [ite_eq_left first] at *
      xgo_run 194
      have none : spentBy tx = [] := ite_eq_left first
      refine leads_connectPut lib gl (.inl rfl) state ready' (by omega) (by xgo_midway) far one two
        small few short low (by omega) (Nat.le_add_left _ _) view ?_ ?_ ?_
        (by simp only [readMemory]) fun q last hs' zero zero' coins spent fresh far' _ =>
          ⟨hs', _, _, coins, spent.fewer (Nat.le_add_left _ _), fresh, far', ?result⟩
      case result =>
        rw [CoinTable.connectTx?, none, ite_eq_left (fun _ mem => nomatch mem)]
        exact ⟨zero, zero', rfl, (List.append_nil _).symm⟩
      all_goals assumption
    · rw [ite_eq_right first] at *
      have eq := spentBy_slots first
      have number : (spentBy tx).length = (slots tx).length := by rw [eq, List.length_map]
      have every : (∀ o ∈ spentBy tx, (t.entry o).isSome) ↔
          ∀ x ∈ slots tx, (t.entry x.input.prevout).isSome := by simp [eq]
      xgo_run 262
      rw [number] at state
      refine leads_name (fun last => SpendState G S V _ (r 4) (r 0) (G.deep + 632) [] _ p bs txs hs
        zs (r 7) n t l ((slots tx).length + e) last ∧ readLE last (r 4) 8 = readLE m (r 4) 8 ∧
        readLE last (r 4 + 18446744073709551608#64) 8 = r 5 ∧
        SpendKept r height (slots tx).length (S.data (S.data (r 3) + 8#64)) p last)
        ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, now.stores ?_, pool.stores now.able ?_,
          coins.same lib.maps ?here, state.spent.same ?there⟩, ?_, ?_,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ ?loop
      case loop =>
        clear now pool state code' sigs scripts merkle sizes code
        intro last ⟨state, back, base, kept⟩
        refine leads_spendEach (xs := slots tx) (D := 816) lib gl rows (by rwa [slots_length]) low
          ready' (by omega) (by omega) (Nat.le_add_right _ _) args view far (slots tx).length 0 _ _
          _ t l (Nat.zero_add _) state (by xgo_midway) ⟨kept, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
        case refine_8 =>
          intro v g heap all state mid slots
          rw [List.drop_zero] at all state
          rw [← eq] at state
          refine leads_connectPut lib gl (.inr rfl) state ready' (by omega) mid far one two small
            few short low (by omega) (Nat.le_add_left _ _) view slots.at0 slots.at3 slots.at1
            slots.map fun q last hs' zero zero' coins spent fresh far' _ =>
              ⟨hs', _, _, coins, spent, fresh, far', ?_⟩
          rw [CoinTable.connectTx?, ite_eq_left (every.mpr all)]
          exact ⟨zero, zero', rfl, rfl⟩
        case refine_9 =>
          intro v last t' l' no some pool coins spent
          rw [List.drop_zero] at no
          refine ⟨hs, t', l', coins.grow lib.maps (Nat.le_add_right _ _), spent,
            pool.split.1.fresh m, far, ?_⟩
          rw [CoinTable.connectTx?, ite_eq_right (every.not.mpr no)]
          exact some
        all_goals first | assumption | simp only [↓readPut]
      case here =>
        refine fun s mem => pool.same (w := [(r 4 + 18446744073709551432#64, 184)]) ?_ ?_ s
          (List.mem_append_left _ mem) <;> xgo_side
      case there =>
        refine fun s mem => pool.same (w := [(r 4 + 18446744073709551432#64, 184)]) ?_ ?_ s
          (List.mem_append_right _ mem) <;> xgo_side
      all_goals first | simp only [readMemory] | xgo_side
  case view =>
    refine fun s mem => pool.same (w := [(r 4 + 18446744073709551432#64, 184),
      (r 4 + 8#64, 32)]) ?_ ?_ s (List.mem_append_left _ mem) <;> xgo_side
  case list =>
    refine fun s mem => pool.same (w := [(r 4 + 18446744073709551432#64, 184),
      (r 4 + 8#64, 32)]) ?_ ?_ s (List.mem_append_right _ mem) <;> xgo_side
  case high =>
    simp only [readMemory, height_low low]
    exact height_stored low
  all_goals first | simp only [readMemory] | xgo_side

end BtcLean.Impl.ISA.X86.Chain
