import BtcLean.Impl.ISA.RV64.Chain.Go.Rows
import BtcLean.Impl.ISA.RV64.Chain.Go.SpendKey
import BtcLean.Impl.ISA.X86.Chain.BtcdSequenceStep

/-!
  # The loop over the inputs in btcd's calcSequenceLock on x86-64

  Checked claims:
  * `leads_lockEach`: the loop computes the lock of all inputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CoinMapView FoundCoin Given InputAt Pointers copy_halves
  keyAt_copy same_all)
open BtcLean.Impl.ISA.RV64.Chain (SequenceLockAt median_small)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs ks : List (Word × Nat)} {cost depth n upper D : Nat} {p a d : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {post : State → Prop} {h : BlockHeader} {l : List BlockHeader}
  {fs : Word}

/-- The registers at the head of the loop. -/
structure LockRegs (a d : Word) (len j : Nat) (q : Nat → Word) : Prop where
  /-- The lock. -/
  lock : q 0 = a
  /-- The number of the next input. -/
  index : q 1 = BitVec.ofNat 64 j
  /-- The number of inputs. -/
  size : q 7 = BitVec.ofNat 64 len
  /-- The array. -/
  list : q 9 = d

set_option maxRecDepth 65536 in
/-- The loop goes on with the input `j`. -/
theorem leads_lockEach {xs : List SegwitInput} (lib : CoinRuntime G V) (sort : SortLibrary G)
    (gl : SequenceInputs G S) (deep : G.deep + 72 ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 40)] [(u 7, 8)] D cost) (big : 232 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40))
    (obj : Owned (reads G.p) (writes G.p) 8 (a, 16))
    (off : Away (a, 16) [(u 4 + 18446744073709551384#64, 232), (u 4 + 8#64, 40), (u 4, 8),
      (u 7, 8)]) (view : Shown (reads G.p) 8 (u 7, 8))
    (node : ChainAt G.base S (u 3) (h :: l)) (some : l ≠ [])
    (rows : Pointers G.base S (InputAt G.base S) d xs) (few : xs.length < 2 ^ 31)
    (have_ : ∀ x ∈ xs, (t.entry x.input.prevout).isSome)
    (old : ∀ x ∈ xs, t.heightAt x.input.prevout ≤ l.length) (low : l.length + 65536 ≤ 2 ^ 31)
    (r : Nat) : ∀ (j k : Nat) (pair : Int × Int) (q : Nat → Word) (g : Flags) (heap : Memory),
    j + r = xs.length → r * (3 * G.fee + 176) ≤ k →
    LockState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) a depth k p bs txs hs ks t n heap →
    LockKept u a p d xs.length upper heap → SequenceLockAt heap a pair →
    Midway G 224 u start q heap →
    -1 ≤ pair.1 ∧ pair.1 < 2 ^ 31 → -1 ≤ pair.2 ∧ pair.2 < 2 ^ 33 →
    LockRegs a d xs.length j q →
    (∀ q g last,
      LockState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) a depth 0 p bs txs hs ks t n last →
      LockKept u a p d xs.length upper last →
      SequenceLockAt last a
        (t.locks (ancestorMedianTimePast l.length l) ((xs.drop j).map (·.input)) pair) →
      Midway G 224 u start q last → (∀ s ∈ hs ++ ks, Same s heap last) → q 0 = a →
      Leads G.p G.lib ⟨0x7a7575#64, q, g, last, fs⟩ post) →
    Leads G.p G.lib ⟨0x7a73a0#64, q, g, heap, fs⟩ post := by
  induction r with
  | zero =>
    intro j k pair q g heap eq cheap state kept lock mid one two regs done
    obtain rfl : j = xs.length := by omega
    obtain ⟨code, now, pool, coins⟩ := state
    have connect := code.connect
    obtain ⟨at0, at1, at7, at9⟩ := regs
    have mid' := mid
    have ready' := ready
    xgo_resume 224
    xgo_run
    rw [ite_eq_left le_rfl]
    exact done q _ heap ⟨code, now.cheaper (Nat.zero_le _), pool, coins⟩ kept
      (by simpa [CoinTable.locks] using lock) mid' (fun _ _ _ _ => rfl) at0
  | succ r ih =>
    intro j k pair q g heap eq cheap state kept lock mid one two regs done
    have lt : j < xs.length := by omega
    obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, now, pool, coins⟩ := state
    obtain ⟨node_, tx_, saved_, lock_, count, list, upper_, map⟩ := kept
    obtain ⟨at0, at1, at7, at9⟩ := regs
    delta lockWrites lockHolds at *
    obtain ⟨shown, own, input⟩ := rows.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    have entry := have_ _ (List.getElem_mem lt)
    have height := old _ (List.getElem_mem lt)
    rw [List.drop_eq_getElem_cons lt, List.map_cons, CoinTable.locks, List.foldl_cons] at done
    have key := input.key now.world.still
    generalize xs[j] = x at *
    generalize same_o : x.input.prevout = o at *
    have words : Shown (reads G.p) 8 _ := input.shown
    have own' := input.own
    have number' := input.sequence
    clear input
    obtain ⟨time_, height_⟩ := lock
    have ready' := ready
    xgo_resume 224
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 434
    simp only [index_eight]
    xgo_run
    generalize at_y : readLE S.start (d + BitVec.ofNat 64 (8 * j)) 8 = y at *
    replace at_y : S.data (d + BitVec.ofNat 64 (8 * j)) = y := at_y
    rw [at_y] at words own' key number'
    refine leads_name (fun mid => SequenceCode G mid ∧
      Changes [(u 4 + 18446744073709551384#64, 232)] heap mid ∧
      Copy heap mid (u 4 + 18446744073709551432#64) y 36 ∧
      LockKept u a p d xs.length upper mid ∧
      SequenceLockAt mid a pair ∧ readLE mid (u 4 + 18446744073709551472#64) 8 = BitVec.ofNat 64 j ∧
      readLE mid (u 4 + 18446744073709551504#64) 8 = y ∧
      readLE mid (u 4 + 18446744073709551384#64) 8 = 0x7a73ef#64 ∧
      readLE mid (u 4) 8 = readLE start (u 4) 8 ∧
      readLE mid (u 4 + 18446744073709551608#64) 8 = u 5)
      ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩,
        by region, by copy_halves 9, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_,
        ?_, ?_, ?_, ?_⟩ ?onward
    case onward =>
      clear sigs scripts merkle sizes code connect header node_ tx_ saved_ lock_ map count list
        upper_ time_ height_ back saved
      intro mid ⟨code, stores, copy, kept, lock, index, point, link, back, saved⟩
      have one' := pool.same (w := [(u 4 + 18446744073709551384#64, 232)]) (by region) stores
      obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
      replace coins := coins.same lib.maps fun s mem => one' s (List.mem_append_left _ mem)
      replace key := (keyAt_copy copy).trans key
      clear stores copy
      refine leads_findCoin lib.maps now pool (t := t) (n := n) (o := o) (bs := bs) (txs := txs)
        ?coins ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ ?key ?_ ?call
      case coins => exact coins
      case key => exact key
      case call =>
        obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩ := code
        obtain ⟨node_, tx_, saved_, lock_, count, list, upper_, map⟩ := kept
        obtain ⟨time_, height_⟩ := lock
        xgo_next v last ⟨pool, bytes, coins, slot, c, value, found⟩
        have same := same_all one' bytes
        have kept : LockKept u a p d xs.length upper last := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have lock : SequenceLockAt last a pair := by
          refine ⟨?_, ?_⟩ <;> simp only [readMemory]
          exact height_
        have index' : readLE last (u 4 + 18446744073709551472#64) 8 = BitVec.ofNat 64 j := by
          simp only [readMemory]
        obtain ⟨e, at_e⟩ := Option.isSome_iff_exists.mp entry
        have height' : t.heightAt o = e.coin.provenance.height := by
          rw [CoinTable.heightAt, at_e]
          rfl
        unfold FoundCoin at found
        rw [at_e] at found
        obtain ⟨-, object, -⟩ := found
        have cells : Shown (reads G.p) 8 (c, 40) := object.cells.toShown
        have some' := object.some
        have number := object.height
        rw [← height'] at number
        xgo_run
        rw [ite_eq_right some']
        xgo_run 532
        have real : ¬BitVec.ofNat 32 (t.heightAt o) = 2147483647#32 := fun same => by
          have := congrArg BitVec.toNat same
          simp only [BitVec.toNat_ofNat] at this
          omega
        have seq := x.input.sequence.toNat_lt
        simp only [narrow_ofNat]
        rw [ite_eq_right real, wide_small (show t.heightAt o < 2 ^ 32 by omega),
          wide_small (show x.input.sequence.toNat < 2 ^ 32 by omega)]
        rw [Nat.succ_mul] at cheap
        refine leads_lockStep (k := k) (x := x.input) (height := t.heightAt o) lib sort gl deep
          (by omega) ready' big args obj off node some ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩,
            connect⟩, header⟩, now, pool, coins⟩ kept lock ?mid one two ?_ ?_ (by omega)
          height fun w g after state kept lock' mid same' at0 index'' => ?step
        case mid => xgo_midway
        case step =>
          have next_ := step_low (x := x.input) (height := t.heightAt o) (pair := pair)
            (time := ancestorMedianTimePast l.length l) (fun _ => median_small _) (by omega) one two
          have kept' := kept
          obtain ⟨node_, tx_, saved_, lock_, count, list, upper_, map⟩ := kept
          obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, now, pool, coins⟩ :=
            state
          rw [index'] at index''
          have ready := ready'
          clear back saved
          xgo_resume 224
          xgo_run 416
          refine ih (j + 1) (k - (3 * G.fee + 176)) _ _ _ after (by omega) (by omega)
            ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, now, pool, coins⟩ kept'
            lock' ?mid next_.1 next_.2 ⟨?_, ?_, ?_, ?_⟩ fun q g last' state kept lock mid same'' =>
              done q g last' state kept lock mid (same_all same (same_all same' same''))
          case mid => xgo_midway
          all_goals simp only [↓readPut]
          rw [BitVec.ofNat_add]
        all_goals simp only [↓readPut]
      all_goals xgo_side
    all_goals simp only [readMemory]
    exact height_

end BtcLean.Impl.ISA.X86.Chain
