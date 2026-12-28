import BtcLean.Impl.ISA.RV64.Chain.BtcdInputCheck
import BtcLean.Impl.ISA.RV64.Chain.Go.MaturityAt

/-!
  # The loop over the inputs in btcd's CheckTransactionInputs on RV64

  Checked claims:
  * `leads_inputEach`: the loop adds the amounts of the coins, or the function returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs : List (Word × Nat)} {cost depth k height n i : Nat} {p d : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}

/-- The registers at the head of the loop. -/
structure InputLoopRegs (G : Program) (u : Nat → Word) (d : Word) (len j sum : Nat)
    (q : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551280#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The number of inputs. -/
  size : q 5 = BitVec.ofNat 64 len
  /-- The place of the next pointer. -/
  place : q 6 = d + BitVec.ofNat 64 (8 * j)
  /-- The sum of the amounts. -/
  total : q 7 = BitVec.ofNat 64 sum
  /-- The number of the next input. -/
  index : q 8 = BitVec.ofNat 64 j
  /-- The transaction. -/
  at10 : q 10 = u 10
  /-- The view. -/
  at12 : q 12 = u 12

set_option maxRecDepth 65536 in
/-- The loop goes on with the input `j`. The coins of the inputs before have the sum `sum`. -/
theorem leads_inputEach {xs : List SegwitInput} (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 10)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 240 ≤ depth) (cheap : idCost G tx + 6 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551280#64, 336))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 32))
    (away : Separate (inputWrites (u 2)) [(u 12, 8)]) (view : Shown G.p.readable 8 (u 12, 8))
    (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread) (low : height < 2 ^ 31) (old : MaturityAt G S (u 13))
    (rows : Pointers G S (InputAt G S) d xs) (few : xs.length < 2 ^ 31) (r : Nat) :
    ∀ (j sum : Nat) (q : Nat → Word) (heap : Memory) (new : List (Word × Nat)),
    j + r = xs.length → sum ≤ maxMoney →
    InputState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) depth new k p bs txs hs t n heap →
    InputKept u height p heap →
    readLE heap (u 2 + 18446744073709551400#64) 8 = BitVec.ofNat 64 xs.length →
    InputLoopRegs G u d xs.length j sum q →
    (∀ q last hs', q 11 = ruleErrorTable → BlockCoins G S V last p bs txs hs' t n →
      (∀ s ∈ hs', Fresh G start last hs s) →
      t.inputSum height ((xs.drop j).map (·.input.prevout)) sum = none → claim q last) →
    (∀ total q last new,
      t.inputSum height ((xs.drop j).map (·.input.prevout)) sum = some total → total ≤ maxMoney →
      InputState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) depth new k p bs txs hs t n last →
      InputKept u height p last → (∀ s ∈ hs, Same s heap last) →
      InputLoopRegs G u d xs.length xs.length total q →
      readLE last (u 2 + 18446744073709551392#64) 8 = BitVec.ofNat 64 total →
      Leads G.p G.lib ⟨0x2fbe86#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectInputsBase, u, start⟩ ws cost claim)) →
    Leads G.p G.lib ⟨0x2fbb12#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectInputsBase, u, start⟩ ws cost claim) := by
  induction r with
  | zero =>
    intro j sum q heap new eq fits state kept count regs _ done
    obtain rfl : j = xs.length := by omega
    obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
      coins⟩ := state
    obtain ⟨back, tx_, number, saved, params, map⟩ := kept
    obtain ⟨top, thread, at5, at6, at7, at8, at10, at12⟩ := regs
    delta inputWrites inputHolds at *
    obtain ⟨clear, clear', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear clear'
    have still := now.world.still
    have skirts := now.skirts
    go_run
    rw [ite_eq_left le_rfl]
    obtain ⟨now, pool'⟩ := now.commit pool (m' := Btcd.RiscV.storeLE 8 heap
      (u 2 + 18446744073709551392#64) (BitVec.ofNat 64 sum)) (by
        have : Changes [(u 2 + 18446744073709551280#64, 336)] heap (Btcd.RiscV.storeLE 8 heap
          (u 2 + 18446744073709551392#64) (BitVec.ofNat 64 sum)) := by region
        exact this.mono (by simp))
    have same : ∀ s ∈ hs, Same s heap _ := pool.same (w := [(u 2 + 18446744073709551280#64, 336)])
      (by region) (m' := Btcd.RiscV.storeLE 8 heap
        (u 2 + 18446744073709551392#64) (BitVec.ofNat 64 sum)) (by region)
    refine done sum q _ new (by simp [CoinTable.inputSum]) fits ⟨⟨⟨jumps, reads, sigs, scripts,
      merkle, sizes, sanity, code⟩, connect⟩, now, pool', coins.same lib.maps same⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ same ⟨top, thread, at5, at6, at7, at8, at10, at12⟩ ?_
    all_goals simp only [readMemory]
  | succ r ih =>
    intro j sum q heap new eq fits state kept count regs bad done
    have lt : j < xs.length := by omega
    have state' := state
    obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
      coins⟩ := state
    obtain ⟨back, tx_, number, saved, params, map⟩ := kept
    obtain ⟨top, thread, at5, at6, at7, at8, at10, at12⟩ := regs
    have away' := away
    delta inputWrites inputHolds at *
    obtain ⟨clear, clear', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear clear'
    have still := now.world.still
    have skirts := now.skirts
    obtain ⟨shown, own, input⟩ := rows.at_ lt
    have next : d + (BitVec.ofNat 64 (8 * j) + 8#64) = d + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [← BitVec.add_assoc] at next
    generalize at_z : d + BitVec.ofNat 64 (8 * j) = z at *
    rw [List.drop_eq_getElem_cons lt, List.map_cons, CoinTable.inputSum] at bad done
    have key := input.key still
    generalize xs[j].input.prevout = o at *
    have words := input.shown
    have own' := input.own
    clear input
    have at_y : readLE S.start z 8 = S.data z := rfl
    generalize S.data z = y at *
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run 0x138
    refine leads_name (fun mid => ConnectCode G.p mid ∧
      Changes [(u 2 + 18446744073709551280#64, 336)] heap mid ∧
      Copy heap mid (u 2 + 18446744073709551336#64) y 36 ∧ InputKept u height p mid ∧
      readLE mid (u 2 + 18446744073709551400#64) 8 = BitVec.ofNat 64 xs.length ∧
      readLE mid (u 2 + 18446744073709551392#64) 8 = BitVec.ofNat 64 sum ∧
      readLE mid (u 2 + 18446744073709551376#64) 8 = BitVec.ofNat 64 j ∧
      readLE mid (u 2 + 18446744073709551608#64) 8 = z ∧
      readLE mid (u 2 + 18446744073709551408#64) 8 = y)
      ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, by region,
        copy_halves (n := 9) fun j lt => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_
    · interval_cases j <;>
        simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory] <;>
          exact half_copied _ _
    case refine_13 =>
      clear jumps reads sigs scripts merkle sizes sanity code connect back tx_ number saved params
        map count
      intro mid ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, stores,
        copy, ⟨back, tx_, number, saved, params, map⟩, count, total, index, place, point⟩
      have one' := pool.same (w := [(u 2 + 18446744073709551280#64, 336)]) (by region) stores
      obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
      replace coins := coins.same lib.maps one'
      replace key := (keyAt_copy copy).trans key
      clear stores copy
      have still := now.world.still
      rw [← List.append_nil hs] at pool
      go_run
      refine leads_findCoin lib.maps now pool (t := t) (n := n) (o := o) (bs := bs)
        (txs := txs) ?coins ?type ?stores ?link ?top ?thread ?deep ?sub ?use ?inner ?own ?shown
        ?key ?far ?next
      case coins => exact coins
      case key => exact key
      case deep => omega
      case next =>
        go_next v last ⟨pool, bytes, coins, slot, c, value, found⟩
        rw [List.append_nil] at pool bytes
        have same : ∀ s ∈ hs, Same s heap last := same_all one' bytes
        have kept : InputKept u height p last := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have count' : readLE last (u 2 + 18446744073709551400#64) 8 =
            BitVec.ofNat 64 xs.length := by simp only [readMemory]
        have total' : readLE last (u 2 + 18446744073709551392#64) 8 = BitVec.ofNat 64 sum := by
          simp only [readMemory]
        have index' : readLE last (u 2 + 18446744073709551376#64) 8 = BitVec.ofNat 64 j := by
          simp only [readMemory]
        have place' : readLE last (u 2 + 18446744073709551608#64) 8 = z := by
          simp only [readMemory]
        have point' : readLE last (u 2 + 18446744073709551408#64) 8 = y := by
          simp only [readMemory]
        have state : InputState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) depth new k p bs txs hs
            t n last :=
          ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
            coins⟩
        refine leads_inputCheck (k := k) (i := i) (tx := tx) (sum := sum) (o := o) (a := c) lib gl
          one two small deep cheap frame args away' link thread' low old state kept ?_ total' fits
          ?_ ?_ slot value found (fun q last hs' table coins fresh no =>
            bad q last hs' table coins fresh ?_) fun q c at_ mature fits' top thread at10 => ?_
        · unfold InputPlace
          rw [point']
          exact ⟨by region, by region⟩
        · assumption
        · assumption
        · cases coin : coinOf (t.entry o) with
          | none => rfl
          | some c => exact ite_eq_right fun both => no c coin both.1 both.2
        · rw [at_, Option.bind_some, ite_eq_left ⟨mature, fits'⟩] at bad done
          have kept' := kept
          obtain ⟨back, tx_, number, saved, params, map⟩ := kept
          go_run 0xda
          refine ih (j + 1) (sum + c.output.value.toNat) _ last _ (by omega) fits' state kept'
            count' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ bad fun total q last' new' eq le state kept
              same' => done total q last' new' eq le state kept
                fun s mem => same_trans (same s mem) (same' s mem)
          all_goals simp only [↓readPut]
          · exact next
          · rw [BitVec.ofNat_add]
      all_goals go_side
    all_goals simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
