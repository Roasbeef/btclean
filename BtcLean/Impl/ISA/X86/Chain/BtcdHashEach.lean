import BtcLean.Impl.ISA.X86.Chain.BtcdHashCheck
import BtcLean.Impl.ISA.X86.Chain.BtcdInputEach

/-!
  # The loop over the inputs in btcd's CountP2SHSigOps on x86-64

  Checked claims:
  * `leads_hashEach`: the loop adds the counts of the inputs, or the function returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Given InputAt Pointers copy_halves keyAt_copy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs : List (Word × Nat)} {cost depth k n i D : Nat} {p d : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}
  {g₀ : Flags} {fs : Word}

/-- The registers at the head of the loop. -/
structure HashLoopRegs (u : Nat → Word) (d : Word) (len j sum : Nat) (q : Nat → Word) :
    Prop where
  /-- The transaction. -/
  at0 : q 0 = u 0
  /-- The view. -/
  at1 : q 1 = u 1
  /-- The number of inputs. -/
  size : q 2 = BitVec.ofNat 64 len
  /-- The number of the next input. -/
  index : q 3 = BitVec.ofNat 64 j
  /-- The array. -/
  list : q 6 = d
  /-- The sum of the counts. -/
  total : q 7 = BitVec.ofNat 64 sum

set_option maxRecDepth 65536 in
/-- The loop goes on with the input `j`. The inputs before have the count `sum`. -/
theorem leads_hashEach {xs : List SegwitInput} (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 0)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 424 ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 24)] [(u 1, 8)] D cost) (big : 248 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (view : Shown (reads G.p) 8 (u 1, 8))
    (rows : Pointers G.base S (InputAt G.base S) d xs) (few : xs.length < 2 ^ 31)
    (short : ∀ x ∈ xs, x.input.scriptSig.code.val.length < 2 ^ 31) (r : Nat) :
    ∀ (j sum k : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (new : List (Word × Nat)),
    j + r = xs.length → sum + t.hashSum (xs.drop j) < 2 ^ 63 →
    idCost G tx + r * (6 * G.fee) ≤ k →
    CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 24 depth new k p bs txs hs t n heap →
    CostKept u p heap → Midway G 240 u start q heap →
    readLE heap (u 4 + 18446744073709551488#64) 8 = BitVec.ofNat 64 xs.length →
    readLE heap (u 4 + 18446744073709551600#64) 8 = d →
    HashLoopRegs u d xs.length j sum q →
    (∀ q last, CostError G S V start p bs txs hs t n q last → ¬t.HasCoins (xs.drop j) →
      claim q last) →
    (∀ q g last new k, t.HasCoins (xs.drop j) →
      CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 24 depth new k p bs txs hs t n last →
      Midway G 240 u start q last →
      q 7 = BitVec.ofNat 64 (sum + t.hashSum (xs.drop j)) →
      Leads G.p G.lib ⟨0x7c27ca#64, q, g, last, fs⟩
        (Returned G ⟨btcdAMD64ConnectP2SHBase, u, g₀, start, fs⟩ ws cost claim)) →
    Leads G.p G.lib ⟨0x7c2564#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectP2SHBase, u, g₀, start, fs⟩ ws cost claim) := by
  induction r with
  | zero =>
    intro j sum k q g heap new eq fits cheap state kept mid count list regs _ done
    obtain rfl : j = xs.length := by omega
    have state' := state
    obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
    obtain ⟨at0, at1, at2, at3, at6, at7⟩ := regs
    have ready' := ready
    rw [List.drop_length] at done
    xgo_resume 240
    xgo_run
    rw [ite_eq_left le_rfl]
    refine done _ _ _ new k nofun state' (by xgo_midway) ?_
    exact at7
  | succ r ih =>
    intro j sum k q g heap new eq fits cheap state kept mid count list regs bad done
    have lt : j < xs.length := by omega
    obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
    obtain ⟨tx_, saved, map⟩ := kept
    obtain ⟨at0, at1, at2, at3, at6, at7⟩ := regs
    delta costWrites costHolds at *
    obtain ⟨shown, own, input⟩ := rows.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    have key := input.key now.world.still
    have less := short _ (List.getElem_mem lt)
    rw [List.drop_eq_getElem_cons lt] at bad done fits
    generalize xs[j] = x at *
    have words : Shown (reads G.p) 8 _ := input.shown
    have own' := input.own
    have ready' := ready
    xgo_resume 240
    have apart : Apart (u 4 + 18446744073709551368#64, 248) (u 1, 8) :=
      away (u 1, 8) (by simp)
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 160
    generalize at_y : readLE S.start (d + BitVec.ofNat 64 j <<< 3) 8 = y at *
    replace at_y : S.data (d + BitVec.ofNat 64 (8 * j)) = y := by rw [← index_eight]; exact at_y
    rw [at_y] at words own' key input
    xgo_run
    refine leads_name (fun mid => ConnectCode G mid ∧
      Changes [(u 4 + 18446744073709551368#64, 248)] heap mid ∧
      Copy heap mid (u 4 + 18446744073709551436#64) y 36 ∧ CostKept u p mid ∧
      HashLoopSaved (u 4) xs.length j sum d y mid ∧
      readLE mid (u 4 + 18446744073709551368#64) 8 = 0x7c25b3#64 ∧
      readLE mid (u 4) 8 = readLE start (u 4) 8 ∧
      readLE mid (u 4 + 18446744073709551608#64) 8 = u 5)
      ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, by region, by copy_halves 9,
        ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ ?onward
    case onward =>
      clear sigs scripts merkle sizes code connect tx_ saved map count list
      intro mid ⟨code, stores, copy, kept, held, link, back, saved⟩
      replace key := (keyAt_copy copy).trans key
      have same₁ := pool.same (w := [(u 4 + 18446744073709551368#64, 248)]) (by region) stores
      obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
      replace coins := coins.same lib.maps same₁
      clear stores copy
      rw [← List.append_nil hs] at pool
      refine leads_findCoin lib.maps now pool (t := t) (n := n) (o := x.input.prevout) (bs := bs)
        (txs := txs) ?coins ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ ?key ?_ ?call
      case coins => exact coins
      case key => exact key
      case call =>
        obtain ⟨tx_, view_, map⟩ := kept
        obtain ⟨count, index, total, list, point⟩ := held
        obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
        xgo_next v last ⟨pool, bytes, coins, slot, c, value, found⟩
        rw [List.append_nil] at pool bytes
        have kept : CostKept u p last := by
          refine ⟨?_, ?_, ?_⟩ <;> simp only [readMemory]
        have saved' : HashLoopSaved (u 4) xs.length j sum d y last := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have mid : Midway G 240 u start v last := by xgo_midway
        have state : CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 24 depth new k p bs txs hs
            t n last := ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩
        have none : coinOf (t.entry x.input.prevout) = none → ¬t.HasCoins (x :: xs.drop (j + 1)) :=
          fun no all => by
            have := all x List.mem_cons_self
            rw [no] at this
            cases this
        have more {c : Coin} (at_ : coinOf (t.entry x.input.prevout) = some c) :
            t.hashSum (x :: xs.drop (j + 1)) =
              inputPayToScriptHashSigOps x.input.scriptSig.code.val c +
                t.hashSum (xs.drop (j + 1)) := CoinTable.coinSum_cons at_
        refine leads_hashCheck (k := k) (i := i) (tx := tx) (sum := sum) (input := x) (a := c) lib
          gl one two small deep ?_ ready' big args state kept saved' mid input less
          (fun c at_ => ?_) slot value found (fun q last out no => bad q last out (none no))
          fun q g last c at_ state kept saved' mid at10 => ?_
        · rw [Nat.succ_mul] at cheap
          omega
        · rw [more at_] at fits
          omega
        · rw [more at_] at fits done
          have has : t.HasCoins (xs.drop (j + 1)) → t.HasCoins (x :: xs.drop (j + 1)) :=
            fun all y mem => by
              rcases List.mem_cons.mp mem with rfl | mem
              · rw [at_]; rfl
              · exact all y mem
          have state' := state
          have kept' := kept
          have mid' := mid
          obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
          obtain ⟨tx_, saved, map⟩ := kept
          obtain ⟨count, index, total, list, point⟩ := saved'
          delta costWrites costHolds at *
          have ready'' := ready'
          xgo_resume 240
          xgo_run 132
          refine ih (j + 1) (sum + inputPayToScriptHashSigOps x.input.scriptSig.code.val c)
            (k - 6 * G.fee) _ _ last new (by omega) (by omega) ?_ state' kept' (by xgo_midway)
            count list ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (fun q last out no => bad q last out fun all => no
              fun y mem => all y (List.mem_cons_of_mem _ mem)) fun q g last new k all state mid
                at7 => done q g last new k (has all) state mid ?_
          · rw [Nat.succ_mul] at cheap
            omega
          case refine_8 =>
            rw [← Nat.add_assoc]
            exact at7
          all_goals simp only [↓readPut]
          rw [BitVec.ofNat_add]
      all_goals xgo_side
    all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
