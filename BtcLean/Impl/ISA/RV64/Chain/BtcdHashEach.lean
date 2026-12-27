import BtcLean.Impl.ISA.RV64.Chain.BtcdHashCheck

/-!
  # The loop over the inputs in btcd's CountP2SHSigOps on RV64

  Checked claims:
  * `leads_hashEach`: the loop adds the counts of the inputs, or the function returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs : List (Word × Nat)} {cost depth n i : Nat} {p d : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}

/-- The registers at the head of the loop. -/
structure HashLoopRegs (G : Program) (u : Nat → Word) (d : Word) (len j sum : Nat)
    (q : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551376#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The number of inputs. -/
  size : q 5 = BitVec.ofNat 64 len
  /-- The place of the next pointer. -/
  place : q 6 = d + BitVec.ofNat 64 (8 * j)
  /-- The sum of the counts. -/
  total : q 7 = BitVec.ofNat 64 sum
  /-- The number of the next input. -/
  index : q 8 = BitVec.ofNat 64 j
  /-- The transaction. -/
  at10 : q 10 = u 10
  /-- The view. -/
  at12 : q 12 = u 12

set_option maxRecDepth 65536 in
/-- The loop goes on with the input `j`. The inputs before have the count `sum`. -/
theorem leads_hashEach {xs : List SegwitInput} (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 10)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 392 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551376#64, 240))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (away : Separate (costWrites (u 2) 24) [(u 12, 8)]) (view : Shown G.p.readable 8 (u 12, 8))
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (rows : Pointers G S (InputAt G S) d xs) (few : xs.length < 2 ^ 31)
    (short : ∀ x ∈ xs, x.input.scriptSig.code.val.length < 2 ^ 31) (r : Nat) :
    ∀ (j sum k : Nat) (q : Nat → Word) (heap : Memory) (new : List (Word × Nat)),
    j + r = xs.length → sum + t.hashSum (xs.drop j) < 2 ^ 63 →
    idCost G tx + r * (6 * G.fee) ≤ k →
    CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 24 depth new k p bs txs hs t n heap →
    CostKept u p heap →
    readLE heap (u 2 + 18446744073709551496#64) 8 = BitVec.ofNat 64 xs.length →
    HashLoopRegs G u d xs.length j sum q →
    (∀ q last, CostError G S V start p bs txs hs t n q last → ¬t.HasCoins (xs.drop j) →
      claim q last) →
    (∀ q last new k, t.HasCoins (xs.drop j) →
      CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 24 depth new k p bs txs hs t n last →
      CostKept u p last →
      HashLoopRegs G u d xs.length xs.length (sum + t.hashSum (xs.drop j)) q →
      Leads G.p G.lib ⟨0x2f47e4#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectP2SHBase, u, start⟩ ws cost claim)) →
    Leads G.p G.lib ⟨0x2f45fa#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectP2SHBase, u, start⟩ ws cost claim) := by
  induction r with
  | zero =>
    intro j sum k q heap new eq fits cheap state kept count regs _ done
    obtain rfl : j = xs.length := by omega
    have state' := state
    obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
      coins⟩ := state
    have regs' := regs
    obtain ⟨top, thread, at5, at6, at7, at8, at10, at12⟩ := regs
    have still := now.world.still
    rw [List.drop_length] at done
    go_run
    rw [ite_eq_left le_rfl]
    exact done q heap new k nofun state' kept regs'
  | succ r ih =>
    intro j sum k q heap new eq fits cheap state kept count regs bad done
    have lt : j < xs.length := by omega
    obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
      coins⟩ := state
    obtain ⟨back, tx_, saved, map⟩ := kept
    obtain ⟨top, thread, at5, at6, at7, at8, at10, at12⟩ := regs
    have away' := away
    delta costWrites costHolds at *
    obtain ⟨clear, clear', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear clear'
    have still := now.world.still
    have skirts := now.skirts
    obtain ⟨shown, own, input⟩ := rows.at_ lt
    have next : d + (BitVec.ofNat 64 (8 * j) + 8#64) = d + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [← BitVec.add_assoc] at next
    generalize at_z : d + BitVec.ofNat 64 (8 * j) = z at *
    have less := short _ (List.getElem_mem lt)
    rw [List.drop_eq_getElem_cons lt] at bad done fits
    have key := input.key still
    generalize xs[j] = x at *
    have words := input.shown
    have own' := input.own
    have at_y : readLE S.start z 8 = S.data z := rfl
    generalize S.data z = y at *
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run 0xd0
    refine leads_name (fun mid => ConnectCode G.p mid ∧
      Changes [(u 2 + 18446744073709551376#64, 240)] heap mid ∧
      Copy heap mid (u 2 + 18446744073709551444#64) y 36 ∧ CostKept u p mid ∧
      HashLoopSaved (u 2) xs.length j sum z y mid)
      ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, by region,
        copy_halves (n := 9) fun j lt => ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ ?_
    · interval_cases j <;>
        simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory] <;>
          exact half_copied _ _
    case refine_11 =>
      clear jumps reads sigs scripts merkle sizes sanity code connect back tx_ saved map count
      intro mid ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, stores,
        copy, ⟨back, tx_, saved, map⟩, ⟨count, index, total, place, point⟩⟩
      have one' := pool.same (w := [(u 2 + 18446744073709551376#64, 240)]) (by region) stores
      obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
      replace coins := coins.same lib.maps one'
      replace key := (keyAt_copy copy).trans key
      clear stores copy
      have still := now.world.still
      rw [← List.append_nil hs] at pool
      go_run
      refine leads_findCoin lib.maps now pool (t := t) (n := n) (o := x.input.prevout) (bs := bs)
        (txs := txs) ?coins ?type ?stores ?link ?top ?thread ?deep ?sub ?use ?inner ?own ?shown
        ?key ?far ?next
      case coins => exact coins
      case key => exact key
      case deep => omega
      case next =>
        go_next v last ⟨pool, bytes, coins, slot, c, value, found⟩
        rw [List.append_nil] at pool bytes
        have kept : CostKept u p last := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have saved' : HashLoopSaved (u 2) xs.length j sum z y last := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have state : CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 24 depth new k p bs txs hs
            t n last :=
          ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
            coins⟩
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
          gl one two small deep ?_ frame args away' link thread' state kept saved' input less
          (fun c at_ => ?_) ?_ ?_ slot value found (fun q last out no => bad q last out (none no))
          fun q last c at_ state kept saved' top thread at6 => ?_
        · rw [Nat.succ_mul] at cheap
          omega
        · rw [more at_] at fits
          omega
        · assumption
        · assumption
        · rw [more at_] at fits done
          have has : t.HasCoins (xs.drop (j + 1)) → t.HasCoins (x :: xs.drop (j + 1)) :=
            fun all y mem => by
              rcases List.mem_cons.mp mem with rfl | mem
              · rw [at_]; rfl
              · exact all y mem
          have state' := state
          have kept' := kept
          obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
            coins⟩ := state
          obtain ⟨back, tx_, saved, map⟩ := kept
          obtain ⟨count, index, total, place, point⟩ := saved'
          delta costWrites costHolds at *
          have still := now.world.still
          go_run 0x72
          refine ih (j + 1) (sum + inputPayToScriptHashSigOps x.input.scriptSig.code.val c)
            (k - 6 * G.fee) _ last new (by omega) (by omega) ?_ state' kept' count
            ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (fun q last out no => bad q last out fun all => no
              fun y mem => all y (List.mem_cons_of_mem _ mem)) fun q last new k all state kept regs
                => done q last new k (has all) state kept ?_
          · rw [Nat.succ_mul] at cheap
            omega
          case refine_10 =>
            rw [← Nat.add_assoc]
            exact regs
          all_goals simp only [↓readPut]
          · exact next
          · rw [BitVec.ofNat_add]
      all_goals go_side
    all_goals simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
