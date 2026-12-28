import BtcLean.Impl.ISA.BlockRules.CoinRepeats
import BtcLean.Impl.ISA.RV64.Chain.BtcdMissEach
import BtcLean.Impl.ISA.RV64.Chain.BtcdRepeatFound
import BtcLean.Impl.ISA.RV64.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.RV64.Chain.Go.Verdict

/-!
  # Looking for repeated transactions in btcd on RV64

  Checked claims:
  * `leads_repeatScan`: `checkBIP0030` returns no error exactly when the view has no coin for the
    outpoints of a list that is not spent.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {m start : Memory}
  {p a d : Word} {hs ks ws new : List (Word × Nat)} {depth k cost n : Nat} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {os : List OutPoint}

/-- What the function keeps in the second loop. -/
structure ScanKept (u : Nat → Word) (len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551296#64) 8 = u 1
  /-- The view. -/
  view : readLE m (u 2 + 32#64) 8 = u 13
  /-- The number of outpoints. -/
  count : readLE m (u 2 + 18446744073709551496#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m (u 13) 8 = p

set_option maxRecDepth 65536 in
/-- The loop looks at the outpoints from the number `i` on. -/
theorem leads_repeatScan (lib : CoinRuntime G V) (types : BtcdTypes S)
    (list : OutPointsAt G S d os) (deep : G.deep ≤ depth) (cheap : 4 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551296#64, 320))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 32))
    (view : Shown G.p.readable 8 (u 13, 8))
    (away : Separate (repeatWrites (u 2)) [(u 13, 8), (u 10 + 184#64, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (coins : BlockCoins G S V m p bs txs hs t n) (r : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (heap : Memory), i + r = os.length → ConnectCode G.p heap →
    Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551296#64) depth
      (repeatWrites (u 2)) (repeatHolds (u 2) (u 13) (u 10)) new k heap →
    Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551296#64)
      (repeatHolds (u 2) (u 13) (u 10)) (hs ++ ks) heap →
    (∀ s ∈ hs ++ ks, Same s m heap) → ScanKept u os.length p heap →
    q 2 = u 2 + 18446744073709551296#64 → q 27 = G.thread →
    q 5 = d + BitVec.ofNat 64 (36 * i) → q 6 = BitVec.ofNat 64 i →
    (∀ o ∈ os.take i, t.gone o) →
    Leads G.p G.lib ⟨0x2fb8da#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectNoRepeatsBase, u, start⟩ ws cost fun q last =>
        Verdict (∀ o ∈ os, t.gone o) (q 10) ∧ (∀ s ∈ hs ++ ks, Same s m last) ∧
          Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551296#64) depth
            (repeatWrites (u 2)) (repeatHolds (u 2) (u 13) (u 10)) new 0 last ∧
          Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551296#64)
            (repeatHolds (u 2) (u 13) (u 10)) (hs ++ ks) last) := by
  induction r with
  | zero =>
    intro i q heap eq code now pool same kept top thread at5 at6 none
    obtain rfl : i = os.length := by omega
    obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ := code
    obtain ⟨back, saved, count, map⟩ := kept
    rw [List.take_length] at none
    go_run
    rw [ite_eq_left le_rfl]
    go_run
    go_return
    exact ⟨.yes none rfl, same, now.cheaper (Nat.zero_le _), pool⟩
  | succ r ih =>
    intro i q heap eq code now pool same kept top thread at5 at6 none
    have lt : i < os.length := by omega
    have few := list.few
    obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ := code
    obtain ⟨back, saved, count, map⟩ := kept
    have away' := away
    delta repeatWrites repeatHolds at *
    obtain ⟨clear, clear', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear clear'
    have still := now.world.still
    have skirts := now.skirts
    have words := outPoints_words list lt
    obtain ⟨own, -, key⟩ := list.at_ lt still
    have next : d + (BitVec.ofNat 64 (36 * i) + 36#64) = d + BitVec.ofNat 64 (36 * (i + 1)) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [← BitVec.add_assoc] at next
    generalize d + BitVec.ofNat 64 (36 * i) = z at *
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run 0x232
    refine leads_name (fun mid => ConnectCode G.p mid ∧
      Changes [(u 2 + 18446744073709551296#64, 320)] heap mid ∧
      Copy heap mid (u 2 + 18446744073709551452#64) z 36 ∧ ScanKept u os.length p mid ∧
      readLE mid (u 2 + 18446744073709551528#64) 8 = BitVec.ofNat 64 i ∧
      readLE mid (u 2 + 18446744073709551552#64) 8 = z)
      ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, by region,
        copy_halves (n := 9) fun j lt => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ ?_
    · interval_cases j <;>
        simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory] <;>
          exact half_copied _ _
    case refine_8 =>
      clear jumps reads sigs scripts merkle sizes sanity code connect back saved count map
      intro mid ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, stores,
        copy, ⟨back, saved, count, map⟩, index, place⟩
      have one := pool.same (w := [(u 2 + 18446744073709551296#64, 320)]) (by region) stores
      obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
      replace same := fun s mem => same_trans (same s mem) (one s mem)
      replace key := (keyAt_copy copy).trans key
      clear one stores copy
      have still := now.world.still
      go_run 0x27c
      refine leads_name (fun mid' => ConnectCode G.p mid' ∧
        Changes [(u 2 + 18446744073709551296#64, 320)] mid mid' ∧
        Copy mid mid' (u 2 + 18446744073709551416#64) (u 2 + 18446744073709551452#64) 36 ∧
        ScanKept u os.length p mid' ∧
        readLE mid' (u 2 + 18446744073709551528#64) 8 = BitVec.ofNat 64 i ∧
        readLE mid' (u 2 + 18446744073709551552#64) 8 = z)
        ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, by region,
          copy_halves (n := 9) fun j lt => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ ?_
      · interval_cases j <;>
          simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory] <;>
            exact half_copied _ _
      case refine_8 =>
        clear jumps reads sigs scripts merkle sizes sanity code connect back saved count map index
          place
        intro mid' ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, stores',
          copy', ⟨back, saved, count, map⟩, index, place⟩
        have two := pool.same (w := [(u 2 + 18446744073709551296#64, 320)]) (by region) stores'
        obtain ⟨now, pool⟩ := now.commit pool (stores'.mono (by simp))
        replace same := fun s mem => same_trans (same s mem) (two s mem)
        replace key := (keyAt_copy copy').trans key
        clear two stores' copy'
        have still := now.world.still
        go_run
        refine leads_findCoin lib.maps now pool (t := t) (n := n) (o := os[i]) (bs := bs)
          (txs := txs) ?coins ?type ?stores ?link ?top ?thread deep ?sub ?use ?inner ?own ?shown
          ?key ?far ?next
        case coins => exact coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem)
        case key => exact key
        case next =>
          go_next v last ⟨pool, bytes, coins, slot, c, value, found⟩
          replace same := fun s mem => same_trans (same s mem) (bytes s mem)
          have kept : ScanKept u os.length p last := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
          have index' : readLE last (u 2 + 18446744073709551528#64) 8 = BitVec.ofNat 64 i := by
            simp only [readMemory]
          have place' : readLE last (u 2 + 18446744073709551552#64) 8 = z := by
            simp only [readMemory]
          have go_on (q : Nat → Word) (top : q 2 = u 2 + 18446744073709551296#64)
              (thread : q 27 = G.thread) (gone : t.gone os[i]) :
              Leads G.p G.lib ⟨0x2fb8ce#64, q, last⟩
                (Returned G ⟨btcdRV64ConnectNoRepeatsBase, u, start⟩ ws cost fun q last =>
                  Verdict (∀ o ∈ os, t.gone o) (q 10) ∧ (∀ s ∈ hs ++ ks, Same s m last) ∧
                    Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551296#64) depth
                      (repeatWrites (u 2)) (repeatHolds (u 2) (u 13) (u 10)) new 0 last ∧
                    Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551296#64)
                      (repeatHolds (u 2) (u 13) (u 10)) (hs ++ ks) last) := by
            go_run 0x1da
            refine ih (i + 1) _ last (by omega) ⟨⟨jumps, reads, sigs, scripts, merkle, sizes,
              sanity, code⟩, connect⟩ now pool same kept ?_ ?_ ?_ ?_ fun o mem => ?_
            case refine_5 =>
              rw [List.take_succ_eq_append_getElem lt] at mem
              rcases List.mem_append.mp mem with mem | mem
              · exact none o mem
              · exact List.mem_singleton.mp mem ▸ gone
            all_goals simp only [↓readPut]
            · exact next
            · rw [BitVec.ofNat_add]
          have here := found
          unfold FoundCoin at here
          go_run
          cases entry : t.entry os[i] with
          | none =>
            rw [entry] at here
            rw [ite_eq_left here]
            refine go_on _ ?_ ?_ fun e at_ => ?_
            · simp only [↓readPut]
            · simp only [↓readPut]
            · rw [entry] at at_
              cases at_
          | some e =>
            rw [entry] at here
            obtain ⟨mem, at_, -⟩ := here
            rw [ite_eq_right at_.some]
            have flags := at_.flags
            have cells := at_.cells.toShown
            go_run
            cases spent : e.spent with
            | false =>
              rw [ite_eq_left ((flag_spent e).mpr spent)]
              refine leads_repeatFound lib.rt types ⟨⟨jumps, reads, sigs, scripts, merkle, sizes,
                sanity, code⟩, connect⟩ now pool deep cheap (List.mem_append_left _ mem) at_ frame
                away' link thread' ?_ ?_ ?_ kept.back fun q last' table same' now' pool' =>
                  ⟨.no (fun all => ?_) table, fun s mem => same_trans (same s mem) (same' s mem),
                    now', pool'⟩
              case refine_4 =>
                have := all _ (List.getElem_mem lt) e entry
                rw [spent] at this
                cases this
              all_goals simp only [↓readPut]
            | true =>
              rw [ite_eq_right (by rw [flag_spent, spent]; decide)]
              refine go_on _ ?_ ?_ fun e' at_ => ?_
              · simp only [↓readPut]
              · simp only [↓readPut]
              · rw [entry] at at_
                cases at_
                exact spent
        all_goals go_side
      all_goals simp only [readMemory]
    all_goals simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
