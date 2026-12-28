import BtcLean.Impl.ISA.RV64.Chain.BtcdSequenceStep
import BtcLean.Impl.ISA.RV64.Chain.Go.Rows
import BtcLean.Impl.ISA.RV64.Chain.Go.SpendKey

/-!
  # The loop over the inputs in btcd's calcSequenceLock on RV64

  Checked claims:
  * `leads_lockEach`: the loop computes the lock of all inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs ks : List (Word × Nat)} {cost depth n : Nat} {p a d : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {post : State → Prop} {h : BlockHeader} {l : List BlockHeader}

/-- The registers at the head of the loop. -/
structure LockRegs (G : Program) (u : Nat → Word) (a d : Word) (len j : Nat) (q : Nat → Word) :
    Prop where
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551392#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The number of inputs. -/
  size : q 7 = BitVec.ofNat 64 len
  /-- The place of the next pointer. -/
  place : q 9 = d + BitVec.ofNat 64 (8 * j)
  /-- The number of the next input. -/
  index : q 11 = BitVec.ofNat 64 j
  /-- The lock. -/
  lock : q 10 = a

set_option maxRecDepth 65536 in
/-- The loop goes on with the input `j`. -/
theorem leads_lockEach {xs : List SegwitInput} (lib : CoinRuntime G V) (sort : SortLibrary G)
    (gl : SequenceInputs G S) (deep : G.deep + 72 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551392#64, 224))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (obj : Owned G.p.readable G.p.writable 8 (a, 16))
    (clear : Away (a, 16) [(u 2 + 18446744073709551392#64, 224), (u 2 + 8#64, 40), (u 13, 8)])
    (away : Separate [(u 2 + 18446744073709551392#64, 224), (u 2 + 8#64, 40)] [(u 13, 8)])
    (view : Shown G.p.readable 8 (u 13, 8))
    (node : ChainAt G S (u 11) (h :: l)) (some : l ≠ [])
    (rows : Pointers G S (InputAt G S) d xs) (few : xs.length < 2 ^ 31)
    (have_ : ∀ x ∈ xs, (t.entry x.input.prevout).isSome)
    (old : ∀ x ∈ xs, t.heightAt x.input.prevout ≤ l.length) (low : l.length + 65536 ≤ 2 ^ 31)
    (r : Nat) : ∀ (j k : Nat) (pair : Int × Int) (q : Nat → Word) (heap : Memory),
    j + r = xs.length → r * (3 * G.fee + 176) ≤ k →
    LockState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) a depth k p bs txs hs ks t n heap →
    LockKept u a p xs.length heap → SequenceLockAt heap a pair →
    -1 ≤ pair.1 ∧ pair.1 < 2 ^ 31 → -1 ≤ pair.2 ∧ pair.2 < 2 ^ 33 →
    LockRegs G u a d xs.length j q →
    (∀ q last,
      LockState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) a depth 0 p bs txs hs ks t n last →
      LockKept u a p xs.length last →
      SequenceLockAt last a
        (t.locks (ancestorMedianTimePast l.length l) ((xs.drop j).map (·.input)) pair) →
      (∀ s ∈ hs ++ ks, Same s heap last) → LockRegs G u a d xs.length xs.length q →
      Leads G.p G.lib ⟨0x2dea6e#64, q, last⟩ post) →
    Leads G.p G.lib ⟨0x2de8da#64, q, heap⟩ post := by
  induction r with
  | zero =>
    intro j k pair q heap eq cheap state kept lock one two regs done
    obtain rfl : j = xs.length := by omega
    obtain ⟨code, now, pool, coins⟩ := state
    have connect := code.connect
    have regs' := regs
    obtain ⟨top, thread, at7, at9, at11, at10⟩ := regs
    go_run
    rw [ite_eq_left le_rfl]
    exact done q heap ⟨code, now.cheaper (Nat.zero_le _), pool, coins⟩ kept
      (by simpa [CoinTable.locks] using lock) (fun _ _ _ _ => rfl) regs'
  | succ r ih =>
    intro j k pair q heap eq cheap state kept lock one two regs done
    have lt : j < xs.length := by omega
    obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
      pool, coins⟩ := state
    obtain ⟨back, node_, tx_, saved, lock_, count, map⟩ := kept
    obtain ⟨top, thread, at7, at9, at11, at10⟩ := regs
    have away' := away
    delta lockWrites lockHolds at *
    obtain ⟨clear', clear'', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear' clear''
    have still := now.world.still
    have skirts := now.skirts
    obtain ⟨shown, own, input⟩ := rows.at_ lt
    have next : d + (BitVec.ofNat 64 (8 * j) + 8#64) = d + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [← BitVec.add_assoc] at next
    generalize at_z : d + BitVec.ofNat 64 (8 * j) = z at *
    have entry := have_ _ (List.getElem_mem lt)
    have height := old _ (List.getElem_mem lt)
    rw [List.drop_eq_getElem_cons lt, List.map_cons, CoinTable.locks, List.foldl_cons] at done
    have key := input.key still
    have input' := input
    generalize xs[j] = x at *
    generalize same_o : x.input.prevout = o at *
    have words := input.shown
    have own' := input.own
    clear input
    have at_y : readLE S.start z 8 = S.data z := rfl
    generalize S.data z = y at *
    obtain ⟨time_, height_⟩ := lock
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run 0x1aa
    refine leads_name (fun mid => SequenceCode G.p mid ∧
      Changes [(u 2 + 18446744073709551392#64, 224)] heap mid ∧
      Copy heap mid (u 2 + 18446744073709551444#64) y 36 ∧ LockKept u a p xs.length mid ∧
      SequenceLockAt mid a pair ∧ readLE mid (u 2 + 18446744073709551488#64) 8 = BitVec.ofNat 64 j ∧
      readLE mid (u 2 + 18446744073709551608#64) 8 = z ∧
      readLE mid (u 2 + 18446744073709551512#64) 8 = y)
      ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
        by region, copy_halves (n := 9) fun j lt => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_,
        ?_, ?_⟩ ?_
    · interval_cases j <;>
        simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory] <;>
          exact half_copied _ _
    case refine_14 =>
      clear jumps reads sigs scripts merkle sizes sanity code connect header back node_ tx_ saved
        lock_ map count time_ height_
      intro mid ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
        stores, copy, ⟨back, node_, tx_, saved, lock_, count, map⟩, ⟨time_, height_⟩, index, place,
        point⟩
      have one' := pool.same (w := [(u 2 + 18446744073709551392#64, 224)]) (by region) stores
      obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
      replace coins := coins.same lib.maps fun s mem => one' s (List.mem_append_left _ mem)
      replace key := (keyAt_copy copy).trans key
      clear stores copy
      have still := now.world.still
      go_run
      refine leads_findCoin lib.maps now pool (t := t) (n := n) (o := o) (bs := bs)
        (txs := txs) ?coins ?type ?stores ?link ?top ?thread ?deep ?sub ?use ?inner ?own ?shown
        ?key ?far ?next
      case coins => exact coins
      case key => exact key
      case deep => omega
      case next =>
        go_next v last ⟨pool, bytes, coins, slot, c, value, found⟩
        have same := same_all one' bytes
        have kept : LockKept u a p xs.length last := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have lock : SequenceLockAt last a pair := by
          refine ⟨?_, ?_⟩ <;> simp only [readMemory]
          exact height_
        have index' : readLE last (u 2 + 18446744073709551488#64) 8 = BitVec.ofNat 64 j := by
          simp only [readMemory]
        have place' : readLE last (u 2 + 18446744073709551608#64) 8 = z := by
          simp only [readMemory]
        have point' : readLE last (u 2 + 18446744073709551512#64) 8 = y := by
          simp only [readMemory]
        obtain ⟨e, at_e⟩ := Option.isSome_iff_exists.mp entry
        have height' : t.heightAt o = e.coin.provenance.height := by
          rw [CoinTable.heightAt, at_e]
          rfl
        unfold FoundCoin at found
        rw [at_e] at found
        obtain ⟨-, object, -⟩ := found
        have cells := object.cells
        have some' := object.some
        have number := object.height
        rw [← height'] at number
        go_run
        rw [ite_eq_right some']
        go_run
        rw [height_signed (by omega)]
        have real : ¬BitVec.ofNat 64 (t.heightAt o) = 2147483647#64 := fun same => by
          have := congrArg BitVec.toNat same
          simp only [BitVec.toNat_ofNat] at this
          omega
        rw [ite_eq_right real]
        rw [Nat.succ_mul] at cheap
        refine leads_lockStep (k := k) (x := x) (height := t.heightAt o) lib sort gl deep (by omega)
          frame args obj clear away' node some input' ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle,
            sizes, sanity, code⟩, connect⟩, header⟩, now, pool, coins⟩ kept lock one two point' ?_
          ?_ ?_ (by omega) height
          fun w after state kept lock' same' top thread at10 index'' place'' => ?_
        case refine_4 =>
          have next_ := step_low (x := x.input) (height := t.heightAt o) (pair := pair)
            (time := ancestorMedianTimePast l.length l) ?_ (by omega) one two
          · have connect := state.code.connect
            have node_ := kept.node
            have tx_ := kept.tx
            have count := kept.count
            rw [index'] at index''
            rw [place'] at place''
            go_run 0x142
            refine ih (j + 1) (k - (3 * G.fee + 176)) _ _ after (by omega) (by omega) state kept
              lock' next_.1 next_.2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ fun q last' state kept lock same'' =>
                done q last' state kept lock (same_all same (same_all same' same''))
            all_goals simp only [↓readPut]
            · exact next
            · rw [BitVec.ofNat_add]
          · exact fun _ => median_small _
        all_goals simp only [↓readPut]
      all_goals go_side
    all_goals simp only [readMemory]
    exact height_

end BtcLean.Impl.ISA.RV64.Chain
