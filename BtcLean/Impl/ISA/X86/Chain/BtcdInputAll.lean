import BtcLean.Impl.ISA.X86.Chain.BtcdInputEach
import BtcLean.Impl.ISA.X86.Chain.BtcdInputHigh
import BtcLean.Impl.ISA.X86.Chain.BtcdInputOuts
import BtcLean.Impl.ISA.X86.Chain.BtcdTxCoinbase
import BtcLean.Impl.ISA.X86.Chain.Go.Compare
import BtcLean.Impl.ISA.X86.Chain.Go.Verdict

/-!
  # Checking the inputs of a transaction in btcd on x86-64

  Checked claims:
  * `leads_checkInputs`: `CheckTransactionInputs` returns no error exactly when the coins of the
    view cover the outputs, are old enough and have amounts in range. It returns the fee.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able BlockCoins CoinMapView Fresh Given MaturityAt same_all)
open BtcLean.Impl.ISA.RV64.Chain (coinbase_slots null_parts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m start : Memory}
  {hs : List (Word × Nat)} {height n i : Nat} {p : Word} {bs : List Word} {txs : List Tx}
  {tx : Tx} {t : CoinTable}
  {g₀ : Flags} {fs : Word}

/-- The check takes at most this much from the heap. -/
def inputsCost (G : Program) (tx : Tx) : Nat := idCost G tx + 6 * G.fee

/-- The result of `CheckTransactionInputs`. -/
def InputResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n height : Nat)
    (tx : Tx) (q : Nat → Word) (last : Memory) : Prop :=
  Verdict (tx.Coinbase ∨ t.InputsOk height tx) (q 3) ∧
    (tx.Coinbase ∨ t.InputsOk height tx →
      q 0 = BitVec.ofNat 64 (if tx.Coinbase then 0 else t.inputFee height tx) ∧
        ∀ s ∈ hs, Same s m last) ∧
    ∃ hs', BlockCoins G.base S V last p bs txs hs' t n ∧ ∀ s ∈ hs', Fresh G.base m last hs s

set_option maxRecDepth 65536 in
/-- The btcutil.Tx is at RAX, RBX has the height, the view is at RCX, and the parameters of the
chain are at RDI. -/
theorem leads_checkInputs (lib : CoinRuntime G V) (gl : CoinInputs G S) (code : ConnectCode G m)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] ([(r 1, 8)] ++ hs) (G.deep + 592) (inputsCost G tx))
    (able : ∀ s ∈ hs, Able G.base S s) (apart : ∀ s ∈ hs, Away s [(r 4, 8), (r 1, 8)])
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32))
    (view : Shown (reads G.p) 8 (r 1, 8)) (map : readLE m (r 1) 8 = p)
    (coins : BlockCoins G.base S V m p bs txs hs t n) (one : bs[i]? = some (r 0))
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (pos : 0 < tx.body.inputs.val.length)
    (sums : tx.valueOut ≤ maxMoney) (at11 : r 3 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (old : MaturityAt G.base S (r 7)) :
    Leads G.p G.lib ⟨btcdAMD64ConnectInputsBase, r, g₀, m, fs⟩
      (Returned G ⟨btcdAMD64ConnectInputsBase, r, g₀, m, fs⟩ ([(r 4 + 8#64, 32)] ++ hs)
        (inputsCost G tx) (InputResult G S V m p bs txs hs t n height tx)) := by
  have pool := ready.pool able apart (n := 344) (by omega) rfl
  have ready' := ready.known
  have box := coins.box one two
  have msg := box.msg
  have head : Shown (reads G.p) 8 _ := box.shown
  have head' := box.own
  have body : Shown (reads G.p) 8 _ := msg.shown
  have body' := msg.own
  have ins := msg.inputs
  have count := msg.ins.len
  simp only [BitVec.add_assoc, addLiterals] at count
  have length : (slots tx).length = tx.body.inputs.val.length := by
    rw [← slots_inputs, List.length_map]
  clear ready able apart
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
  xgo_start 336
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run 60
  refine leads_name (fun mid => InputState G S V ⟨r 4, [(r 4 + 8#64, 32)] ++ hs, inputsCost G tx, m⟩
      (r 4) (r 1) (G.deep + 248) [] (inputsCost G tx) p bs txs hs t n mid ∧
      InputKept r height p mid ∧ (∀ s ∈ hs, Same s m mid) ∧
      readLE mid (r 4) 8 = readLE m (r 4) 8 ∧ readLE mid (r 4 + 18446744073709551608#64) 8 = r 5)
    ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now.stores ?_,
      pool.stores now.able ?_, coins.same lib.maps ?same⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?same, ?_, ?_⟩
    ?rest
  case same => exact pool.same (w := inputWrites (r 4)) (by region) (by region)
  case rest =>
    clear now pool coins sigs scripts merkle sizes code connect map
    intro mid ⟨state, kept, same, back, saved⟩
    have first (yes : tx.Coinbase) (q : Nat → Word) (g : Flags) (heap : Memory)
        (state : InputState G S V ⟨r 4, [(r 4 + 8#64, 32)] ++ hs, inputsCost G tx, m⟩ (r 4) (r 1)
          (G.deep + 248) [] (inputsCost G tx) p bs txs hs t n heap)
        (kept : InputKept r height p heap) (same : ∀ s ∈ hs, Same s m heap)
        (mid : Midway G 336 r m q heap) (at2 : q 2 = 1#64) :
        Leads G.p G.lib ⟨0x7cc003#64, q, g, heap, fs⟩
          (Returned G ⟨btcdAMD64ConnectInputsBase, r, g₀, m, fs⟩ ([(r 4 + 8#64, 32)] ++ hs)
            (inputsCost G tx) (InputResult G S V m p bs txs hs t n height tx)) := by
      obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
      clear back saved
      have ready' := ready'
      xgo_resume 336
      xgo_run
      xgo_return
      exact ⟨.yes (.inl yes) rfl, fun _ => ⟨by rw [ite_eq_left yes]; simp only [↓readPut], same⟩,
        hs, coins, pool.fresh m⟩
    have other (no : ¬tx.Coinbase) (q : Nat → Word) (g : Flags) (heap : Memory)
        (state : InputState G S V ⟨r 4, [(r 4 + 8#64, 32)] ++ hs, inputsCost G tx, m⟩ (r 4) (r 1)
          (G.deep + 248) [] (inputsCost G tx) p bs txs hs t n heap)
        (kept : InputKept r height p heap) (same : ∀ s ∈ hs, Same s m heap)
        (mid : Midway G 336 r m q heap) (at2 : q 2 = 0#64) (at0 : q 0 = r 0) (at1 : q 1 = r 1) :
        Leads G.p G.lib ⟨0x7cc003#64, q, g, heap, fs⟩
          (Returned G ⟨btcdAMD64ConnectInputsBase, r, g₀, m, fs⟩ ([(r 4 + 8#64, 32)] ++ hs)
            (inputsCost G tx) (InputResult G S V m p bs txs hs t n height tx)) := by
      obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
      obtain ⟨tx_, number, saved_, params, map⟩ := kept
      clear back saved
      have ready'' := ready'
      xgo_resume 336
      xgo_run 265
      refine leads_name (fun mid => InputState G S V ⟨r 4, [(r 4 + 8#64, 32)] ++ hs,
          inputsCost G tx, m⟩ (r 4) (r 1) (G.deep + 248) [] (inputsCost G tx) p bs txs hs t n mid ∧
        InputKept r height p mid ∧ (∀ s ∈ hs, Same s heap mid) ∧
        InputSlots (r 4) (S.data (S.data (r 0) + 8#64)) (slots tx).length mid ∧
        readLE mid (r 4) 8 = readLE m (r 4) 8 ∧
        readLE mid (r 4 + 18446744073709551608#64) 8 = r 5)
        ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now.stores ?_,
          pool.stores now.able ?_, coins.same lib.maps ?same'⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?same',
          ⟨?_, ?_⟩, ?_, ?_⟩ ?rest'
      case same' => exact pool.same (w := inputWrites (r 4)) (by region) (by region)
      case rest' =>
        clear now pool coins sigs scripts merkle sizes code connect tx_ number saved_ params map
          back saved
        intro mid ⟨state, kept, same', held, back, saved⟩
        replace same := same_all same same'
        have spends : tx.body.spends = (slots tx).map (·.input.prevout) := by
          rw [TxBody.spends, ← slots_inputs, List.map_map]
          rfl
        refine leads_inputEach (xs := slots tx) (d := S.data (S.data (r 0) + 8#64)) (i := i)
          (tx := tx) lib gl one two small (by omega) le_rfl ready'' (by omega) args view low old ins
          (by rw [length]; exact many) (slots tx).length 0 0 _ _ mid [] (Nat.zero_add _)
          (Nat.zero_le _) state kept ?mid held ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          (fun q last hs' table coins fresh none => ?bad) fun total q g last new sum le state kept
            mid same' at0 at9 total' => ?good
        case mid => xgo_midway
        case bad =>
          rw [List.drop_zero, ← spends] at none
          refine ⟨.no (fun yes => ?_) table, fun yes => ?_, hs', coins, fresh⟩
          all_goals
            rcases yes with yes | ⟨n, some_, -⟩
            · exact absurd yes no
            · rw [none] at some_
              cases some_
        case good =>
          rw [List.drop_zero, ← spends] at sum
          replace same := same_all same same'
          have state' := state
          have kept' := kept
          have mid' := mid
          obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
          obtain ⟨tx_, number, saved_, params, map⟩ := kept
          have still := now.world.still
          have outs := msg.outs.len
          have rows := msg.outputs
          simp only [BitVec.add_assoc, addLiterals] at outs
          have money : maxMoney = 2100000000000000 := by decide
          rw [money] at sums le
          clear back saved
          have ready' := ready''
          xgo_resume 336
          xgo_run 1561
          refine leads_inputOuts connect still rows msg.outs.small
            tx.body.outputs.val.length 0 0 _ _ (Nat.zero_add _) ?_ ?_ ?_ ?_
            fun v g at3 kept => ?sum
          case sum =>
            have sp := kept 4 (by simp)
            have bp := kept 5 (by simp)
            have at0' := kept 0 (by simp)
            have at9' := kept 9 (by simp)
            have at14 := kept 14 (by simp)
            have at46 := kept 46 (by simp)
            have at47 := kept 47 (by simp)
            have at48 := kept 48 (by simp)
            simp only [↓readPut] at sp bp at0' at9' at14 at46 at47 at48
            have onward : Forward v := by rw [Forward, at48]; exact mid'.forward
            clear kept at48
            rw [Nat.zero_add] at at3
            change v 3 = BitVec.ofNat 64 tx.valueOut at at3
            have ok : t.InputsOk height tx ↔ tx.valueOut ≤ total := by
              unfold CoinTable.InputsOk
              simp [sum]
            have mid' : Midway G 336 r m v last := by xgo_midway
            xgo_run
            rw [toInt_small (by omega), toInt_small (by omega)]
            refine leads_branch (fun cover => ?_) fun short => ?_
            · have accept := ok.mpr (by omega)
              xgo_run
              xgo_return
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
              refine inputError_high (k := inputsCost G tx) lib gl one two small (by omega) ?_
                ready' (by omega) _ _ _ _ state' kept' mid' ?_
                fun q last hs' table coins fresh => ⟨.no reject table, fun yes => absurd yes reject,
                  hs', coins, fresh⟩
              · unfold inputsCost
                omega
              · assumption
          all_goals simp only [↓readPut]
        all_goals simp only [↓readPut]
      all_goals first | simp only [readMemory] | region
    obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := state.code
    have still := state.now.world.still
    have pos' : 0 < (slots tx).length := by omega
    xgo_run
    refine leads_branch (fun one' => ?_) fun more => ?_
    · have only_ : (slots tx).length = 1 := by
        have := congrArg BitVec.toNat one'
        simp only [BitVec.toNat_ofNat] at this
        omega
      obtain ⟨x, only⟩ := List.length_eq_one_iff.mp only_
      have rows := ins
      rw [only] at rows
      obtain ⟨shown', inside, input, -⟩ := rows
      replace shown' : Shown (reads G.p) 8 _ := shown'
      have vout := input.index
      have len_ : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
      have shownx : Shown (reads G.p) 8 _ := input.shown
      have ownx := input.own
      have wide := x.input.prevout.vout.toNat_lt
      have index : BitVec.setWidth 32 (BitVec.ofNat 64 x.input.prevout.vout.toNat) =
          4294967295#32 ↔ BitVec.ofNat 64 x.input.prevout.vout.toNat = 4294967295#64 := by
        rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth]
        simp only [BitVec.toNat_ofNat]
        omega
      xgo_run
      refine leads_branch (fun last => ?_) fun more => ?_
      · rw [index] at last
        obtain ⟨-, now, pool, coins⟩ := state
        obtain ⟨tx_, number, saved_, params, map⟩ := kept
        delta inputWrites inputHolds at *
        xgo_run
        xgo_keep pool lib.blocks.texts x.input.prevout.txid.bytes (List.replicate 32 0)
          with q heap eq
        · rw [len_]
        · exact input.hash
        · exact gl.gl.zeroHash
        · rw [len_, List.length_replicate]
        have state : InputState G S V ⟨r 4, [(r 4 + 8#64, 32)] ++ hs, inputsCost G tx, m⟩ (r 4)
            (r 1) (G.deep + 248) [] (inputsCost G tx) p bs txs hs t n heap :=
          ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool,
            coins.same lib.maps bytes⟩
        have kept : InputKept r height p heap := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        replace same := same_all same bytes
        have kept' := kept
        obtain ⟨tx_, number, saved_, params, map⟩ := kept
        xgo_run
        by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
        · rw [ite_eq_left zero] at eq
          rw [ite_eq_left (by rw [flip_byte, eq]; decide)]
          xgo_run 163
          exact first ((coinbase_slots tx).mpr ⟨x, only, (null_parts _).mpr ⟨last, zero⟩⟩) _ _ _
            state kept' same (by xgo_midway) (by simp only [↓readPut])
        · rw [ite_eq_right zero] at eq
          rw [ite_eq_right (by rw [flip_byte, eq]; decide)]
          xgo_run 163
          refine other (fun yes => ?_) _ _ _ state kept' same (by xgo_midway) ?_ ?_ ?_
          · obtain ⟨y, only', null⟩ := (coinbase_slots tx).mp yes
            rw [only] at only'
            cases only'
            exact zero ((null_parts _).mp null).2
          all_goals simp only [↓readPut]
      · rw [index] at more
        xgo_run 163
        refine other (fun yes => ?_) _ _ _ state kept same (by xgo_midway) ?_ ?_ ?_
        · obtain ⟨y, only', null⟩ := (coinbase_slots tx).mp yes
          rw [only] at only'
          cases only'
          exact more (by rw [((null_parts _).mp null).1])
        all_goals simp only [↓readPut]
    · xgo_run 163
      refine other (fun yes => ?_) _ _ _ state kept same (by xgo_midway) ?_ ?_ ?_
      · obtain ⟨x, only, -⟩ := (coinbase_slots tx).mp yes
        exact more (by rw [only]; rfl)
      all_goals simp only [↓readPut]
  all_goals first | simp only [readMemory] | region
  apply BitVec.eq_of_toNat_eq
  simp
  omega

end BtcLean.Impl.ISA.X86.Chain
