import BtcLean.Impl.ISA.BlockRules.CoinRepeats
import BtcLean.Impl.ISA.RV64.Chain.BtcdMissEach
import BtcLean.Impl.ISA.X86.Chain.BtcdRepeatFound
import BtcLean.Impl.ISA.X86.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.X86.Chain.Go.OutPointCopy
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls
import BtcLean.Impl.ISA.X86.Chain.Go.Verdict

/-!
  # Looking for repeated transactions in btcd on x86-64

  Checked claims:
  * `leads_repeatScan`: `checkBIP0030` returns no error exactly when the view has no coin for the
    outpoints of a list that is not spent.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BlockCoins CoinMapView FoundCoin Given Now OutPointsAt Pool
  copy_halves keyAt_copy key_same same_trans)
open BtcLean.Impl.ISA.RV64.Chain (outPoints_words)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {m start : Memory}
  {p a d : Word} {hs ks ws new : List (Word × Nat)} {depth k cost n D : Nat} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {os : List OutPoint}
  {g₀ : Flags} {fs : Word}

/-- What the function keeps in the second loop. -/
structure ScanKept (u : Nat → Word) (len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The view. -/
  view : readLE m (u 4 + 32#64) 8 = u 7
  /-- The number of outpoints. -/
  count : readLE m (u 4 + 18446744073709551480#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m (u 7) 8 = p

set_option maxRecDepth 65536 in
/-- The loop looks at the outpoints from the number `i` on. -/
theorem leads_repeatScan (lib : CoinRuntime G V) (types : BtcdTypes S)
    (list : OutPointsAt G.base S d os) (deep : G.deep ≤ depth) (cheap : 4 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 7, 8), (u 0 + 184#64, 8)] D cost)
    (big : 328 ≤ D) (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32))
    (view : Shown (reads G.p) 8 (u 7, 8))
    (coins : BlockCoins G.base S V m p bs txs hs t n) (r : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory), i + r = os.length →
    Midway G 320 u start q heap → ConnectCode G heap →
    Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551288#64) depth
      (repeatWrites (u 4)) (repeatHolds (u 4) (u 7) (u 0)) new k heap →
    Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551288#64)
      (repeatHolds (u 4) (u 7) (u 0)) (hs ++ ks) heap →
    (∀ s ∈ hs ++ ks, Same s m heap) → ScanKept u os.length p heap →
    q 0 = BitVec.ofNat 64 i → q 2 = d + BitVec.ofNat 64 (36 * i) →
    (∀ o ∈ os.take i, t.gone o) →
    Leads G.p G.lib ⟨0x7cbd96#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectNoRepeatsBase, u, g₀, start, fs⟩ ws cost fun q last =>
        Verdict (∀ o ∈ os, t.gone o) (q 0) ∧ (∀ s ∈ hs ++ ks, Same s m last) ∧
          Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551288#64) depth
            (repeatWrites (u 4)) (repeatHolds (u 4) (u 7) (u 0)) new 0 last ∧
          Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551288#64)
            (repeatHolds (u 4) (u 7) (u 0)) (hs ++ ks) last) := by
  induction r with
  | zero =>
    intro i q g heap eq mid code now pool same kept at0 at2 none
    obtain rfl : i = os.length := by omega
    obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
    obtain ⟨view', count, map⟩ := kept
    rw [List.take_length] at none
    delta repeatWrites repeatHolds at *
    have ready' := ready
    xgo_resume 320
    xgo_run
    rw [ite_eq_left (Int.le_refl _)]
    xgo_run
    xgo_return
    exact ⟨.yes none rfl, same, now.cheaper (Nat.zero_le _), pool⟩
  | succ r ih =>
    intro i q g heap eq mid code now pool same kept at0 at2 none
    have lt : i < os.length := by omega
    have few := list.few
    obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
    obtain ⟨view', count, map⟩ := kept
    delta repeatWrites repeatHolds at *
    have still := now.world.still
    have words := outPoints_words list lt
    obtain ⟨own, shown, key⟩ := list.at_ lt still
    replace shown : Shown (reads G.p) 1 _ := shown
    replace words : Shown (reads G.p) 4 _ := words
    have next : d + (BitVec.ofNat 64 (36 * i) + 36#64) = d + BitVec.ofNat 64 (36 * (i + 1)) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [← BitVec.add_assoc] at next
    generalize d + BitVec.ofNat 64 (36 * i) = z at *
    have ready' := ready
    xgo_resume 320
    have apart : Apart (u 4 + 18446744073709551288#64, 328) (u 7, 8) := away (u 7, 8) (by simp)
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 637
    refine leads_name (fun mid => ConnectCode G mid ∧
      Changes [(u 4 + 18446744073709551288#64, 328)] heap mid ∧
      Copy heap mid (u 4 + 18446744073709551436#64) z 36 ∧ ScanKept u os.length p mid ∧
      readLE mid (u 4 + 18446744073709551512#64) 8 = BitVec.ofNat 64 i ∧
      readLE mid (u 4 + 18446744073709551544#64) 8 = z ∧
      readLE mid (u 4 + 18446744073709551608#64) 8 = u 5)
      ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, by region, by copy_halves 9,
        ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ ?copied
    case copied =>
      clear sigs scripts merkle sizes code connect view' count map
      intro mid ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, stores, copy,
        ⟨view', count, map⟩, index, place, saved'⟩
      have back' : readLE mid (u 4) 8 = readLE start (u 4) 8 := by simp only [readMemory]
      have one := pool.same (w := [(u 4 + 18446744073709551288#64, 328)]) (by region) stores
      obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
      replace same := fun s mem => same_trans (same s mem) (one s mem)
      replace key := (keyAt_copy copy).trans key
      clear one stores copy
      have still := now.world.still
      xgo_run 670
      refine leads_name (fun mid' => ConnectCode G mid' ∧
        Changes [(u 4 + 18446744073709551288#64, 328)] mid mid' ∧
        Copy mid mid' (u 4 + 18446744073709551400#64) (u 4 + 18446744073709551436#64) 36 ∧
        ScanKept u os.length p mid' ∧
        readLE mid' (u 4 + 18446744073709551512#64) 8 = BitVec.ofNat 64 i ∧
        readLE mid' (u 4 + 18446744073709551544#64) 8 = z ∧
        readLE mid' (u 4 + 18446744073709551608#64) 8 = u 5)
        ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, by region, by copy_halves 9,
          ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ ?again
      case again =>
        clear sigs scripts merkle sizes code connect view' count map index place saved'
        intro mid' ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, stores',
          copy', ⟨view', count, map⟩, index, place, saved'⟩
        have back' : readLE mid' (u 4) 8 = readLE start (u 4) 8 := by simp only [readMemory]
        have two := pool.same (w := [(u 4 + 18446744073709551288#64, 328)]) (by region) stores'
        obtain ⟨now, pool⟩ := now.commit pool (stores'.mono (by simp))
        replace same := fun s mem => same_trans (same s mem) (two s mem)
        replace key := (keyAt_copy copy').trans key
        clear two stores' copy'
        have still := now.world.still
        xgo_run
        refine leads_findCoin lib.maps now pool (t := t) (n := n) (o := os[i]) (bs := bs)
          (txs := txs) ?coins ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ ?_ ?_ ?key ?_ ?call
        case coins => exact coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem)
        case key =>
          simp only [↓readPut]
          refine (key_same (?_ : Same (u 4 + 18446744073709551400#64, 36) mid' _)).trans key
          region
        case call =>
          xgo_next v last ⟨pool, bytes, coins, slot, c, value, found⟩
          replace same := fun s mem => same_trans (same s mem) (bytes s mem)
          have kept : ScanKept u os.length p last := by
            refine ⟨?_, ?_, ?_⟩ <;> simp only [readMemory]
          have index' : readLE last (u 4 + 18446744073709551512#64) 8 = BitVec.ofNat 64 i := by
            simp only [readMemory]
          have place' : readLE last (u 4 + 18446744073709551544#64) 8 = z := by
            simp only [readMemory]
          have back'' : readLE last (u 4) 8 = readLE start (u 4) 8 := by simp only [readMemory]
          have saved'' : readLE last (u 4 + 18446744073709551608#64) 8 = u 5 := by
            simp only [readMemory]
          have mid' : Midway G 320 u start v last := by xgo_midway
          have go_on (q : Nat → Word) (g : Flags) (at_ : Midway G 320 u start q last)
              (gone : t.gone os[i]) :
              Leads G.p G.lib ⟨0x7cbd7f#64, q, g, last, fs⟩
                (Returned G ⟨btcdAMD64ConnectNoRepeatsBase, u, g₀, start, fs⟩ ws cost
                  fun q last =>
                  Verdict (∀ o ∈ os, t.gone o) (q 0) ∧ (∀ s ∈ hs ++ ks, Same s m last) ∧
                    Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551288#64) depth
                      (repeatWrites (u 4)) (repeatHolds (u 4) (u 7) (u 0)) new 0 last ∧
                    Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551288#64)
                      (repeatHolds (u 4) (u 7) (u 0)) (hs ++ ks) last) := by
            have ready'' := ready'
            have mid := at_
            clear still
            xgo_resume 320
            xgo_run 566
            refine ih (i + 1) _ _ last (by omega) (by xgo_midway)
              ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ now pool same kept ?_ ?_
              fun o mem => ?_
            case refine_3 =>
              rw [List.take_succ_eq_append_getElem lt] at mem
              rcases List.mem_append.mp mem with mem | mem
              · exact none o mem
              · exact List.mem_singleton.mp mem ▸ gone
            all_goals simp only [↓readPut]
            · rw [BitVec.ofNat_add]
            · exact next
          have here := found
          unfold FoundCoin at here
          xgo_run
          cases entry : t.entry os[i] with
          | none =>
            rw [entry] at here
            rw [ite_eq_left here]
            refine go_on _ _ (by xgo_midway) fun e at_ => ?_
            rw [entry] at at_
            cases at_
          | some e =>
            rw [entry] at here
            obtain ⟨mem, at_, -⟩ := here
            rw [ite_eq_right at_.some]
            have flags := at_.flags
            have cells : Shown (reads G.p) 8 (c, 40) := at_.cells.toShown
            clear still
            have mid := mid'
            xgo_resume 320
            xgo_run
            cases spent : e.spent with
            | false =>
              rw [ite_eq_left ((flag_spent e).mpr spent)]
              refine leads_repeatFound lib.rt types ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩
                now pool deep cheap (List.mem_append_left _ mem) at_ ready' big (by xgo_midway)
                (by simp only [↓readPut])
                fun q last' table same' now' pool' =>
                  ⟨.no (fun all => ?_) table, fun s mem => same_trans (same s mem) (same' s mem),
                    now', pool'⟩
              have := all _ (List.getElem_mem lt) e entry
              rw [spent] at this
              cases this
            | true =>
              rw [ite_eq_right (by rw [flag_spent, spent]; decide)]
              refine go_on _ _ (by xgo_midway) fun e' at_ => ?_
              rw [entry] at at_
              cases at_
              exact spent
        all_goals xgo_side
      all_goals simp only [readMemory]
    all_goals try simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
