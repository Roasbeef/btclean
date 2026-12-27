import BtcLean.Impl.ISA.X86.Chain.BtcdInputCheck

/-!
  # The loop over the inputs in btcd's CheckTransactionInputs on x86-64

  Checked claims:
  * `leads_inputEach`: the loop adds the amounts of the coins, or the function returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BlockCoins CoinMapView Fresh Given InputAt MaturityAt Pointers
  copy_halves keyAt_copy same_all same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs : List (Word × Nat)} {cost depth k height n i : Nat} {p d : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}
  {g₀ : Flags} {fs : Word} {D : Nat}

/-- What the loop keeps on the stack besides the arguments. The array of the inputs is at `d`. -/
structure InputSlots (x d : Word) (len : Nat) (m : Memory) : Prop where
  /-- The number of inputs. -/
  size : readLE m (x + 18446744073709551392#64) 8 = BitVec.ofNat 64 len
  /-- The array. -/
  list : readLE m (x + 18446744073709551600#64) 8 = d

/-- The registers at the head of the loop. -/
structure InputLoopRegs (u : Nat → Word) (d : Word) (len j sum : Nat) (q : Nat → Word) :
    Prop where
  /-- The transaction. -/
  at0 : q 0 = u 0
  /-- The view. -/
  at1 : q 1 = u 1
  /-- The number of inputs. -/
  size : q 2 = BitVec.ofNat 64 len
  /-- The array. -/
  list : q 6 = d
  /-- The number of the next input. -/
  index : q 8 = BitVec.ofNat 64 j
  /-- The sum of the amounts. -/
  total : q 9 = BitVec.ofNat 64 sum

set_option maxRecDepth 65536 in
/-- The loop goes on with the input `j`. The coins of the inputs before have the sum `sum`. -/
theorem leads_inputEach {xs : List SegwitInput} (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 0)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 248 ≤ depth) (cheap : idCost G tx + 6 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 1, 8)] D cost) (big : 344 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32))
    (view : Shown (reads G.p) 8 (u 1, 8)) (low : height < 2 ^ 31)
    (old : MaturityAt G.base S (u 7)) (rows : Pointers G.base S (InputAt G.base S) d xs)
    (few : xs.length < 2 ^ 31) (r : Nat) :
    ∀ (j sum : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (new : List (Word × Nat)),
    j + r = xs.length → sum ≤ maxMoney →
    InputState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) depth new k p bs txs hs t n heap →
    InputKept u height p heap → Midway G 336 u start q heap →
    InputSlots (u 4) d xs.length heap → InputLoopRegs u d xs.length j sum q →
    (∀ q last hs', q 3 = ruleErrorTable → BlockCoins G.base S V last p bs txs hs' t n →
      (∀ s ∈ hs', Fresh G.base start last hs s) →
      t.inputSum height ((xs.drop j).map (·.input.prevout)) sum = none → claim q last) →
    (∀ total q g last new,
      t.inputSum height ((xs.drop j).map (·.input.prevout)) sum = some total → total ≤ maxMoney →
      InputState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) depth new k p bs txs hs t n last →
      InputKept u height p last → Midway G 336 u start q last → (∀ s ∈ hs, Same s heap last) →
      q 0 = u 0 → q 9 = BitVec.ofNat 64 total →
      readLE last (u 4 + 18446744073709551384#64) 8 = BitVec.ofNat 64 total →
      Leads G.p G.lib ⟨0x7c4f1b#64, q, g, last, fs⟩
        (Returned G ⟨btcdAMD64ConnectInputsBase, u, g₀, start, fs⟩ ws cost claim)) →
    Leads G.p G.lib ⟨0x7c4a29#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectInputsBase, u, g₀, start, fs⟩ ws cost claim) := by
  induction r with
  | zero =>
    intro j sum q g heap new eq fits state kept mid held regs _ done
    obtain rfl : j = xs.length := by omega
    obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
    obtain ⟨tx_, number, saved, params, map⟩ := kept
    obtain ⟨at0, at1, at2, at6, at8, at9⟩ := regs
    delta inputWrites inputHolds at *
    have ready' := ready
    xgo_resume 336
    xgo_run
    rw [ite_eq_left le_rfl]
    have stores : Changes [(u 4 + 18446744073709551272#64, 344)] heap
        (Btcd.RiscV.storeLE 8 heap (u 4 + 18446744073709551384#64) (BitVec.ofNat 64 sum)) := by
      region
    have same : ∀ s ∈ hs, Same s heap _ := pool.same (by region) stores
    obtain ⟨now, pool'⟩ := now.commit pool (stores.mono (by simp))
    refine done sum _ _ _ new (by simp [CoinTable.inputSum]) fits
      ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool', coins.same lib.maps same⟩
      ⟨?_, ?_, ?_, ?_, ?_⟩ (by xgo_midway) same at0 at9 ?_
    all_goals simp only [readMemory]
  | succ r ih =>
    intro j sum q g heap new eq fits state kept mid held regs bad done
    have lt : j < xs.length := by omega
    obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
    obtain ⟨tx_, number, saved, params, map⟩ := kept
    obtain ⟨count, list⟩ := held
    obtain ⟨at0, at1, at2, at6, at8, at9⟩ := regs
    delta inputWrites inputHolds at *
    obtain ⟨shown, own, input⟩ := rows.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    have key := input.key now.world.still
    rw [List.drop_eq_getElem_cons lt, List.map_cons, CoinTable.inputSum] at bad done
    generalize xs[j].input.prevout = o at *
    have words : Shown (reads G.p) 8 _ := input.shown
    have own' := input.own
    clear input
    have ready' := ready
    xgo_resume 336
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 288
    simp only [index_eight]
    generalize at_y : readLE S.start (d + BitVec.ofNat 64 (8 * j)) 8 = y at *
    replace at_y : S.data (d + BitVec.ofNat 64 (8 * j)) = y := at_y
    rw [at_y] at words own' key
    xgo_run
    refine leads_name (fun mid => ConnectCode G mid ∧
      Changes [(u 4 + 18446744073709551272#64, 344)] heap mid ∧
      Copy heap mid (u 4 + 18446744073709551328#64) y 36 ∧ InputKept u height p mid ∧
      InputSlots (u 4) d xs.length mid ∧
      readLE mid (u 4 + 18446744073709551384#64) 8 = BitVec.ofNat 64 sum ∧
      readLE mid (u 4 + 18446744073709551368#64) 8 = BitVec.ofNat 64 j ∧
      readLE mid (u 4 + 18446744073709551400#64) 8 = y ∧
      readLE mid (u 4 + 18446744073709551272#64) 8 = 0x7c4a78#64 ∧
      readLE mid (u 4) 8 = readLE start (u 4) 8 ∧
      readLE mid (u 4 + 18446744073709551608#64) 8 = u 5)
      ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, by region, by copy_halves 9,
        ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?onward
    case onward =>
      clear sigs scripts merkle sizes code connect tx_ number saved params map count list
      intro mid ⟨code, stores, copy, kept, held, total, index, place, link, back, saved⟩
      replace key := (keyAt_copy copy).trans key
      have same₁ := pool.same (w := [(u 4 + 18446744073709551272#64, 344)]) (by region) stores
      obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
      replace coins := coins.same lib.maps same₁
      clear stores copy
      rw [← List.append_nil hs] at pool
      refine leads_findCoin lib.maps now pool (t := t) (n := n) (o := o) (bs := bs) (txs := txs)
        ?coins ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ ?key ?_ ?call
      case coins => exact coins
      case key => exact key
      case call =>
        obtain ⟨tx_, number, view_, params, map⟩ := kept
        obtain ⟨count, list⟩ := held
        obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
        xgo_next v last ⟨pool, bytes, coins, slot, c, value, found⟩
        rw [List.append_nil] at pool bytes
        have same := same_all same₁ bytes
        have kept : InputKept u height p last := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have held : InputSlots (u 4) d xs.length last := by
          refine ⟨?_, ?_⟩ <;> simp only [readMemory]
        have total' : readLE last (u 4 + 18446744073709551384#64) 8 = BitVec.ofNat 64 sum := by
          simp only [readMemory]
        have index' : readLE last (u 4 + 18446744073709551368#64) 8 = BitVec.ofNat 64 j := by
          simp only [readMemory]
        have place' : readLE last (u 4 + 18446744073709551400#64) 8 = y := by
          simp only [readMemory]
        have mid : Midway G 336 u start v last := by xgo_midway
        have state : InputState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) depth new k p bs txs hs
            t n last := ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩
        refine leads_inputCheck (k := k) (i := i) (tx := tx) (sum := sum) (o := o) (a := c) lib gl
          one two small deep cheap ready' big args low old state kept ?_ total' fits mid slot value
          found (fun q last hs' table coins fresh no => bad q last hs' table coins fresh ?_)
          fun q g c at_ mature fits' mid at0 => ?_
        · unfold InputPlace
          rw [place']
          exact ⟨by region, by region⟩
        · cases coin : coinOf (t.entry o) with
          | none => rfl
          | some c => exact ite_eq_right fun both => no c coin both.1 both.2
        · rw [at_, Option.bind_some, ite_eq_left ⟨mature, fits'⟩] at bad done
          have kept' := kept
          have held' := held
          have mid' := mid
          obtain ⟨tx_, number, saved, params, map⟩ := kept
          obtain ⟨count, list⟩ := held
          have ready'' := ready'
          xgo_resume 336
          xgo_run 265
          refine ih (j + 1) (sum + c.output.value.toNat) _ _ last _ (by omega) fits' state kept'
            (by xgo_midway) held' ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ bad fun total q g last' new' eq le state
              kept mid same' => done total q g last' new' eq le state kept mid
                fun s mem => same_trans (same s mem) (same' s mem)
          all_goals simp only [↓readPut]
          rw [BitVec.ofNat_add]
      all_goals xgo_side
    all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
