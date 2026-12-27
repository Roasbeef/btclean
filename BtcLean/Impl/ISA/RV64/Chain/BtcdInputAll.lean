import BtcLean.Impl.ISA.RV64.Chain.BtcdInputEach
import BtcLean.Impl.ISA.RV64.Chain.BtcdInputHigh
import BtcLean.Impl.ISA.RV64.Chain.BtcdInputOuts
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxCoinbase
import BtcLean.Impl.ISA.RV64.Chain.Go.Compare
import BtcLean.Impl.ISA.RV64.Chain.Go.Verdict

/-!
  # Checking the inputs of a transaction in btcd on RV64

  Checked claims:
  * `leads_checkInputs`: `CheckTransactionInputs` returns no error exactly when the coins of the
    view cover the outputs, are old enough and have amounts in range. It returns the fee.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m start : Memory}
  {hs : List (Word × Nat)} {height n i : Nat} {p : Word} {bs : List Word} {txs : List Tx}
  {tx : Tx} {t : CoinTable}

/-- The check takes at most this much from the heap. -/
def inputsCost (G : Program) (tx : Tx) : Nat := idCost G tx + 6 * G.fee

/-- The result of `CheckTransactionInputs`. -/
def InputResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n height : Nat)
    (tx : Tx) (q : Nat → Word) (last : Memory) : Prop :=
  Verdict (tx.Coinbase ∨ t.InputsOk height tx) (q 11) ∧
    (tx.Coinbase ∨ t.InputsOk height tx →
      q 10 = BitVec.ofNat 64 (if tx.Coinbase then 0 else t.inputFee height tx) ∧
        ∀ s ∈ hs, Same s m last) ∧
    ∃ hs', BlockCoins G S V last p bs txs hs' t n ∧ ∀ s ∈ hs', Fresh G m last hs s

set_option maxRecDepth 65536 in
/-- The btcutil.Tx is at X10, X11 has the height, the view is at X12, and the parameters of the
chain are at X13. -/
theorem leads_checkInputs (lib : CoinRuntime G V) (gl : CoinInputs G S) (code : ConnectCode G.p m)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] ([(r 12, 8)] ++ hs) (G.deep + 576) (inputsCost G tx))
    (able : ∀ s ∈ hs, Able G S s) (apart : ∀ s ∈ hs, Away s [(r 12, 8)])
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32))
    (view : Shown G.p.readable 8 (r 12, 8)) (map : readLE m (r 12) 8 = p)
    (coins : BlockCoins G S V m p bs txs hs t n) (one : bs[i]? = some (r 10))
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (pos : 0 < tx.body.inputs.val.length)
    (sums : tx.valueOut ≤ maxMoney) (at11 : r 11 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (old : MaturityAt G S (r 13)) :
    Leads G.p G.lib ⟨btcdRV64ConnectInputsBase, r, m⟩
      (Returned G ⟨btcdRV64ConnectInputsBase, r, m⟩ ([(r 2 + 8#64, 32)] ++ hs) (inputsCost G tx)
        (InputResult G S V m p bs txs hs t n height tx)) := by
  have pool := ready.pool able apart (n := 336) (by omega) rfl
  have ready' := ready.known
  have thread_ := ready.thread
  have box := coins.box one two
  have msg := box.msg
  have head := box.shown
  have head' := box.own
  have body := msg.shown
  have body' := msg.own
  have ins := msg.inputs
  have count := msg.ins.len
  simp only [BitVec.add_assoc, addLiterals] at count
  have length : (slots tx).length = tx.body.inputs.val.length := by
    rw [← slots_inputs, List.length_map]
  clear ready able apart
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ := code
  go_start 336
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  have away' : Separate (inputWrites (r 2)) [(r 12, 8)] := by
    refine ⟨?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append] <;> region
  go_run 0x3e
  refine leads_name (fun mid => InputState G S V _ (r 2) (r 12) (G.deep + 240) [] (inputsCost G tx)
      p bs txs hs t n mid ∧ InputKept r height p mid ∧ ∀ s ∈ hs, Same s m mid)
    ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now.stores ?_,
      pool.stores now.able ?_, coins.same lib.maps ?same⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?same⟩ ?rest
  case same => exact pool.same (w := inputWrites (r 2)) (by region) (by region)
  case rest =>
    clear now pool coins jumps reads sigs scripts merkle sizes sanity code connect map
    intro mid ⟨state, kept, same⟩
    have first (yes : tx.Coinbase) (q : Nat → Word) (heap : Memory)
        (state : InputState G S V ⟨r 2, [(r 2 + 8#64, 32)] ++ hs, inputsCost G tx, m⟩ (r 2) (r 12)
          (G.deep + 240) [] (inputsCost G tx) p bs txs hs t n heap)
        (kept : InputKept r height p heap) (same : ∀ s ∈ hs, Same s m heap)
        (top : q 2 = r 2 + 18446744073709551280#64) (thread : q 27 = G.thread)
        (at5 : q 5 = 1#64) :
        Leads G.p G.lib ⟨0x2f60ae#64, q, heap⟩
          (Returned G ⟨btcdRV64ConnectInputsBase, r, m⟩ ([(r 2 + 8#64, 32)] ++ hs)
            (inputsCost G tx) (InputResult G S V m p bs txs hs t n height tx)) := by
      obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
        coins⟩ := state
      obtain ⟨back, tx_, number, saved, params, map⟩ := kept
      go_run
      go_return
      exact ⟨.yes (.inl yes) rfl, fun _ => ⟨by rw [ite_eq_left yes]; simp only [↓readPut], same⟩,
        hs, coins, pool.fresh m⟩
    have other (no : ¬tx.Coinbase) (q : Nat → Word) (heap : Memory)
        (state : InputState G S V ⟨r 2, [(r 2 + 8#64, 32)] ++ hs, inputsCost G tx, m⟩ (r 2) (r 12)
          (G.deep + 240) [] (inputsCost G tx) p bs txs hs t n heap)
        (kept : InputKept r height p heap) (same : ∀ s ∈ hs, Same s m heap)
        (top : q 2 = r 2 + 18446744073709551280#64) (thread : q 27 = G.thread)
        (at5 : q 5 = 0#64) (at10 : q 10 = r 10) (at12 : q 12 = r 12) :
        Leads G.p G.lib ⟨0x2f60ae#64, q, heap⟩
          (Returned G ⟨btcdRV64ConnectInputsBase, r, m⟩ ([(r 2 + 8#64, 32)] ++ hs)
            (inputsCost G tx) (InputResult G S V m p bs txs hs t n height tx)) := by
      have kept' := kept
      have state' := state
      obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
        coins⟩ := state
      obtain ⟨back, tx_, number, saved, params, map⟩ := kept
      have still := now.world.still
      go_run 0xda
      refine leads_name (fun mid => InputState G S V ⟨r 2, [(r 2 + 8#64, 32)] ++ hs,
          inputsCost G tx, m⟩ (r 2) (r 12) (G.deep + 240) [] (inputsCost G tx) p bs txs hs t n mid ∧
        InputKept r height p mid ∧ (∀ s ∈ hs, Same s heap mid) ∧
        readLE mid (r 2 + 18446744073709551400#64) 8 = BitVec.ofNat 64 (slots tx).length)
        ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now.stores ?_,
          pool.stores now.able ?_, coins.same lib.maps ?same'⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?same',
          ?_⟩ ?rest'
      case same' => exact pool.same (w := inputWrites (r 2)) (by region) (by region)
      case rest' =>
        clear state state' kept' now pool coins jumps reads sigs scripts merkle sizes sanity code
          connect back tx_ number saved params map
        intro mid ⟨state, kept, same', count⟩
        replace same := same_all same same'
        have spends : tx.body.spends = (slots tx).map (·.input.prevout) := by
          rw [TxBody.spends, ← slots_inputs, List.map_map]
          rfl
        refine leads_inputEach (xs := slots tx) (d := S.data (S.data (r 10) + 8#64)) (i := i)
          (tx := tx) lib gl one two small (by omega) le_rfl frame args away' view link thread_ low
          old ins (by rw [length]; exact many) (slots tx).length 0 0 _ mid [] (Nat.zero_add _)
          (Nat.zero_le _) state kept count ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          (fun q last hs' table coins fresh none => ⟨.no (fun yes => ?_) table, fun yes => ?_, hs',
            coins, fresh⟩) fun total q last new sum le state kept same' regs total' => ?_
        case refine_9 =>
          rw [List.drop_zero, ← spends] at none
          rcases yes with yes | ⟨n, some_, -⟩
          · exact no yes
          · rw [none] at some_
            cases some_
        case refine_10 =>
          rw [List.drop_zero, ← spends] at none
          rcases yes with yes | ⟨n, some_, -⟩
          · exact absurd yes no
          · rw [none] at some_
            cases some_
        case refine_11 =>
          rw [List.drop_zero, ← spends] at sum
          replace same := same_all same same'
          have state' := state
          have kept' := kept
          obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
            coins⟩ := state
          obtain ⟨back, tx_, number, saved, params, map⟩ := kept
          obtain ⟨top, thread, at5, at6, at7, at8, at10, at12⟩ := regs
          have still := now.world.still
          have outs := msg.outs.len
          have rows := msg.outputs
          simp only [BitVec.add_assoc, addLiterals] at outs
          have money : maxMoney = 2100000000000000 := by decide
          rw [money] at sums le
          go_run 0x472
          refine leads_inputOuts connect still (n := tx.body.outputs.val.length) (i := 0) (t := 0)
            msg.outs.small tx.body.outputs.val (Nat.zero_add _) ?_ ?_ ?_ ?_ fun v at8 kept => ?_
          case refine_5 =>
            have at2 := kept 2 (by simp)
            have at7' := kept 7 (by simp)
            have at10' := kept 10 (by simp)
            have at27 := kept 27 (by simp)
            simp only [↓readPut] at at2 at7' at10' at27
            clear kept
            rw [Nat.zero_add] at at8
            change v 8 = BitVec.ofNat 64 tx.valueOut at at8
            go_run
            rw [toInt_small (by omega), toInt_small (by omega)]
            have ok : t.InputsOk height tx ↔ tx.valueOut ≤ total := by
              unfold CoinTable.InputsOk
              simp [sum]
            refine leads_branch (fun cover => ?_) fun short => ?_
            · have accept := ok.mpr (by omega)
              go_run
              go_return
              refine ⟨.yes (.inr accept) (by simp only [↓readPut]), fun _ => ⟨?_, same⟩, hs, coins,
                pool.fresh m⟩
              simp only [↓readPut]
              rw [ite_eq_right no, CoinTable.inputFee, sum, Option.getD_some]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub]
              simp only [BitVec.toNat_ofNat]
              omega
            · have reject : ¬(tx.Coinbase ∨ t.InputsOk height tx) := by
                rw [ok]
                rintro (yes | le)
                · exact no yes
                · omega
              refine inputError_high (k := inputsCost G tx) lib gl one two small (by omega) ?_ frame
                away' link thread_ _ _ _ state' kept' ?_ ?_ ?_
                fun q last hs' table coins fresh => ⟨.no reject table, fun yes => absurd yes reject,
                  hs', coins, fresh⟩
              · unfold inputsCost
                omega
              all_goals assumption
          all_goals simp only [↓readPut]
          · exact rows
        all_goals simp only [↓readPut]
        simp
      all_goals first | simp only [readMemory] | region
    obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ := state.code
    have still := state.now.world.still
    have pos' : 0 < (slots tx).length := by omega
    have single : BitVec.ofNat 64 (slots tx).length + 18446744073709551615#64 = 0#64 ↔
        (slots tx).length = 1 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    go_run
    refine leads_branch (fun nil => ?_) fun more => ?_
    · obtain ⟨x, only⟩ := List.length_eq_one_iff.mp (single.mp nil)
      have rows := ins
      rw [only] at rows
      obtain ⟨shown', inside, input, -⟩ := rows
      have vout := input.index
      have len_ : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
      have shownx := input.shown
      have ownx := input.own
      have mask : 18446744073709551615#64 >>> 32 = 4294967295#64 := by decide
      go_run
      rw [mask]
      refine leads_branch (fun last => ?_) fun more => ?_
      · go_run
        obtain ⟨-, now, pool, coins⟩ := state
        obtain ⟨back, tx_, number, saved, params, map⟩ := kept
        delta inputWrites inputHolds at *
        go_keep pool lib.blocks.texts x.input.prevout.txid.bytes (List.replicate 32 0)
          with q heap eq
        · rw [len_]
        · exact input.hash
        · exact gl.gl.zeroHash
        · rw [len_, List.length_replicate]
        have state : InputState G S V ⟨r 2, [(r 2 + 8#64, 32)] ++ hs, inputsCost G tx, m⟩ (r 2)
            (r 12) (G.deep + 240) [] (inputsCost G tx) p bs txs hs t n heap :=
          ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
            coins.same lib.maps bytes⟩
        have kept : InputKept r height p heap := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        replace same := same_all same bytes
        have kept' := kept
        obtain ⟨back, tx_, number, saved, params, map⟩ := kept
        by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
        · rw [ite_eq_left zero] at eq
          go_run 0x96
          refine first ((coinbase_slots tx).mpr ⟨x, only, (null_parts _).mpr ⟨last, zero⟩⟩) _ _
            state kept' same ?_ ?_ ?_
          all_goals simp only [↓readPut]
        · rw [ite_eq_right zero] at eq
          go_run 0x96
          refine other (fun yes => ?_) _ _ state kept' same ?_ ?_ ?_ ?_ ?_
          · obtain ⟨y, only', null⟩ := (coinbase_slots tx).mp yes
            rw [only] at only'
            cases only'
            exact zero ((null_parts _).mp null).2
          all_goals simp only [↓readPut]
      · go_run 0x96
        refine other (fun yes => ?_) _ _ state kept same ?_ ?_ ?_ ?_ ?_
        · obtain ⟨y, only', null⟩ := (coinbase_slots tx).mp yes
          rw [only] at only'
          cases only'
          exact more (by rw [((null_parts _).mp null).1])
        all_goals simp only [↓readPut]
    · go_run 0x96
      refine other (fun yes => ?_) _ _ state kept same ?_ ?_ ?_ ?_ ?_
      · obtain ⟨x, only, -⟩ := (coinbase_slots tx).mp yes
        exact more (single.mpr (by rw [only]; rfl))
      all_goals simp only [↓readPut]
  all_goals first | simp only [readMemory] | region
  apply BitVec.eq_of_toNat_eq
  simp
  omega

end BtcLean.Impl.ISA.RV64.Chain
