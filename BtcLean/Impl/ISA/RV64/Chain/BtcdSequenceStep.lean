import BtcLean.Impl.ISA.BlockRules.CoinLocks
import BtcLean.Impl.ISA.RV64.Chain.BtcdMedianTime
import BtcLean.Impl.ISA.RV64.Chain.BtcdSequenceNode
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolBox
import BtcLean.Impl.ISA.RV64.Chain.LockWords
import BtcLean.Impl.ISA.RV64.Chain.SequenceCode

/-!
  # The lock of one input in btcd's calcSequenceLock on RV64

  Checked claims:
  * `leads_lockStep`: for an input and the height of its coin, the function changes the lock like
    `sequenceLockStep`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `calcSequenceLock` writes besides the maps. The lock is at `a`. -/
abbrev lockWrites (x a : Word) : List (Word × Nat) :=
  [(a, 16), (x + 18446744073709551392#64, 224), (x + 8#64, 40)]

/-- What it relies on. The view is at `v`. -/
abbrev lockHolds (x v a : Word) : List (Word × Nat) :=
  [(a, 16), (x + 18446744073709551392#64, 224), (x + 8#64, 40), (v, 8)]

/-- The state of `calcSequenceLock`. -/
structure LockState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v a : Word)
    (depth k : Nat) (p : Word) (bs : List Word) (txs : List Tx) (hs ks : List (Word × Nat))
    (t : CoinTable) (n : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : SequenceCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551392#64) depth (lockWrites x a) (lockHolds x v a) [(a, 16)]
    k heap
  /-- The function owns the coins and other ranges. -/
  pool : Pool G S A (x + 18446744073709551392#64) (lockHolds x v a) (hs ++ ks) heap
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n

/-- What the function keeps on its stack. -/
structure LockKept (u : Nat → Word) (a : Word) (p : Word) (len : Nat) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551392#64) 8 = u 1
  /-- The block. -/
  node : readLE m (u 2 + 16#64) 8 = u 11
  /-- The transaction. -/
  tx : readLE m (u 2 + 24#64) 8 = u 12
  /-- The view. -/
  view : readLE m (u 2 + 32#64) 8 = u 13
  /-- The lock. -/
  lock : readLE m (u 2 + 18446744073709551520#64) 8 = a
  /-- The number of inputs. -/
  count : readLE m (u 2 + 18446744073709551496#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m (u 13) 8 = p

/-- The structure at `a` has the pair of a height and a time. -/
structure SequenceLockAt (m : Memory) (a : Word) (pair : Int × Int) : Prop where
  /-- The time. -/
  time : readLE m a 8 = BitVec.ofInt 64 pair.2
  /-- The height. -/
  height : BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (a + 8#64) 4)) =
    BitVec.ofInt 64 pair.1

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs ks : List (Word × Nat)} {cost depth k height n len : Nat} {p a : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {post : State → Prop} {h : BlockHeader} {l : List BlockHeader}
  {pair : Int × Int}

set_option maxRecDepth 65536 in
/-- The height of the coin is in X5, and the stack has the address of the input. -/
theorem leads_lockStep (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (deep : G.deep + 72 ≤ depth) (cheap : 3 * G.fee + 176 ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551392#64, 224))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (obj : Owned G.p.readable G.p.writable 8 (a, 16))
    (clear : Away (a, 16) [(u 2 + 18446744073709551392#64, 224), (u 2 + 8#64, 40), (u 13, 8)])
    (away : Separate [(u 2 + 18446744073709551392#64, 224), (u 2 + 8#64, 40)] [(u 13, 8)])
    (node : ChainAt G S (u 11) (h :: l)) (some : l ≠ [])
    {x : SegwitInput} {y : Word} (input : InputAt G S y x)
    {q : Nat → Word} {heap : Memory}
    (state : LockState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) a depth k p bs txs hs ks t n heap)
    (kept : LockKept u a p len heap) (lock : SequenceLockAt heap a pair)
    (one : -1 ≤ pair.1 ∧ pair.1 < 2 ^ 31) (two : -1 ≤ pair.2 ∧ pair.2 < 2 ^ 33)
    (point : readLE heap (u 2 + 18446744073709551512#64) 8 = y)
    (top : q 2 = u 2 + 18446744073709551392#64) (thread : q 27 = G.thread)
    (at5 : q 5 = BitVec.ofNat 64 height) (low : height + 65536 ≤ 2 ^ 31) (old : height ≤ l.length)
    (next : ∀ q last, LockState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) a depth
        (k - (3 * G.fee + 176)) p bs txs hs ks t n last → LockKept u a p len last →
      SequenceLockAt last a
        (sequenceLockStep (ancestorMedianTimePast l.length l) pair (x.input, height)) →
      (∀ s ∈ hs ++ ks, Same s heap last) → q 2 = u 2 + 18446744073709551392#64 →
      q 27 = G.thread → q 10 = a →
      readLE last (u 2 + 18446744073709551488#64) 8 =
        readLE heap (u 2 + 18446744073709551488#64) 8 →
      readLE last (u 2 + 18446744073709551608#64) 8 =
        readLE heap (u 2 + 18446744073709551608#64) 8 →
      Leads G.p G.lib ⟨0x2dc44e#64, q, last⟩ post) :
    Leads G.p G.lib ⟨0x2dc4ea#64, q, heap⟩ post := by
  have state' := state
  have kept' := kept
  obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
    pool, coins⟩ := state
  obtain ⟨back, node_, tx_, view, lock_, count, map⟩ := kept
  delta lockWrites lockHolds at *
  have still := now.world.still
  have skirts := now.skirts
  have words := input.shown
  have own := input.own
  have number := input.sequence
  have flag := sequence_mask x.input.sequence sequenceLockTimeDisableFlag
  have kind := sequence_mask x.input.sequence sequenceLockTimeTypeFlag
  have value := sequence_mask x.input.sequence sequenceLockTimeMask
  rw [show sequenceLockTimeDisableFlag.toNat = 2147483648 from rfl] at flag
  rw [show sequenceLockTimeTypeFlag.toNat = 4194304 from rfl, BitVec.and_comm] at kind
  rw [show sequenceLockTimeMask.toNat = 65535 from rfl, BitVec.and_comm] at value
  obtain ⟨clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear' clear''
  have small : relativeLockValue x.input.sequence ≤ 65535 := by
    unfold relativeLockValue
    rw [UInt32.toNat_and]
    exact Nat.and_le_right
  go_run
  rw [flag]
  have value' : BitVec.ofNat 64 x.input.sequence.toNat &&& 65535#64 =
      BitVec.ofNat 64 (relativeLockValue x.input.sequence) := value
  refine leads_branch (fun on => ?_) fun off => ?_
  all_goals first | rw [sequence_zero] at on | rw [sequence_zero] at off
  · go_run
    rw [kind]
    refine leads_branch (fun blocks => ?_) fun seconds => ?_
    all_goals first | rw [sequence_zero] at blocks | rw [sequence_zero] at seconds
    · go_run
      rw [value', lock_sum, ofInt_signed (by omega) (by omega), lock.height,
        ofInt_small (by omega) (by omega), ofInt_small (by omega) (by omega)]
      refine leads_branch (fun below => ?_) fun above => ?_
      · refine next _ heap ⟨state'.code, now.cheaper (Nat.sub_le _ _), pool, coins⟩ kept' ?_
          (fun s mem _ _ => rfl) ?_ ?_ ?_ rfl rfl
        · unfold sequenceLockStep
          rw [ite_eq_right (by simpa using on), ite_eq_right (by simpa using blocks)]
          rw [max_eq_left (by omega)]
          exact lock
        all_goals simp only [↓readPut]
      · go_run 0x12e
        obtain ⟨now, pool'⟩ := now.commit pool (m' := Btcd.RiscV.storeLE 4 heap (a + 8#64)
          (BitVec.ofInt 64 (height + relativeLockValue x.input.sequence - 1))) (by
          have : Changes [(a, 16)] heap (Btcd.RiscV.storeLE 4 heap (a + 8#64)
            (BitVec.ofInt 64 (height + relativeLockValue x.input.sequence - 1))) := by region
          exact this.mono (by simp))
        have same := pool.same (w := [(a, 16)]) (by region) (m' := Btcd.RiscV.storeLE 4 heap
          (a + 8#64) (BitVec.ofInt 64 (height + relativeLockValue x.input.sequence - 1)))
          (by region)
        refine next _ _ ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩,
          header⟩, now.cheaper (Nat.sub_le _ _), pool', coins.same lib.maps fun s mem =>
            same s (List.mem_append_left _ mem)⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ same ?_ ?_ ?_ ?_ ?_
        case refine_8 =>
          unfold sequenceLockStep
          rw [ite_eq_right (by simpa using on), ite_eq_right (by simpa using blocks)]
          dsimp only
          rw [max_eq_right (by omega)]
          refine ⟨?_, ?_⟩
          · simp only [readMemory]
            exact lock.time
          · simp only [readMemory]
            simp only [BitVec.ushiftRight_zero]
            rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _
              (by decide)]
            exact ofInt_signed (by omega) (by omega)
        all_goals simp only [↓readPut, readMemory]
    · go_run
      have rest (q' : Nat → Word) (top : q' 2 = u 2 + 18446744073709551392#64)
          (thread : q' 27 = G.thread) (at5 : q' 5 = BitVec.ofNat 64 (height - 1))
          (at7 : q' 7 = BitVec.ofNat 64 (relativeLockValue x.input.sequence)) :
          Leads G.p G.lib ⟨0x2dc522#64, q', heap⟩ post := by
        have own' := node.1.own
        have shown' := node.1.shown
        have at_ := node.1.height
        go_run
        rw [height_signed (by have := node.1.low; omega), height_signed (by omega)]
        have low' := node.1.low
        rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
        go_run 0x33c
        have stores : Changes [(u 2 + 18446744073709551392#64, 224)] heap
            (Btcd.RiscV.storeLE 4 heap (u 2 + 18446744073709551484#64)
              (BitVec.ofNat 64 (relativeLockValue x.input.sequence))) := by region
        have same := pool.same (w := [(u 2 + 18446744073709551392#64, 224)]) (by region) stores
        obtain ⟨now, pool'⟩ := now.commit pool (stores.mono (by simp))
        clear stores
        have still := now.world.still
        have saved : readLE (Btcd.RiscV.storeLE 4 heap (u 2 + 18446744073709551484#64)
            (BitVec.ofNat 64 (relativeLockValue x.input.sequence)))
              (u 2 + 18446744073709551484#64) 4 =
                BitVec.ofNat 64 (relativeLockValue x.input.sequence) := by
          simp only [readMemory]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.ushiftRight_zero]
          omega
        refine leads_lockAncestor connect still (t := height - 1) (l := h :: l) ?_ ?_ ?_
          fun v found kept => ?_
        · simp only [↓readPut]
          exact node
        · rw [List.length_cons]
          omega
        · simp only [↓readPut]
        have some' : l.length ≠ 0 := by rwa [Ne, List.length_eq_zero_iff]
        have back_ : (h :: l).drop ((h :: l).length - 1 - (height - 1)) =
            ancestorHeaders l.length l (height - 1) := by
          rw [List.length_cons, ancestorHeaders,
            show l.length + 1 - 1 - (height - 1) = l.length - 1 - (height - 1) + 1 by omega,
            List.drop_succ_cons]
        rw [back_] at found
        have more : ancestorHeaders l.length l (height - 1) ≠ [] := by
          rw [← List.length_pos_iff, ancestorHeaders, List.length_drop]
          omega
        obtain ⟨h', l', eq⟩ := List.exists_cons_of_ne_nil more
        rw [eq] at found
        have top' := kept 2 (by simp)
        have thread'' := kept 27 (by simp)
        simp only [↓readPut] at top' thread''
        clear kept
        have clock := median_small (h' :: l')
        have limit : readLE S.start 0x5d0d40#64 8 = 18446744011573954815#64 :=
          gl.limit.read 0 8 18446744011573954815 (by decide)
        have limitShown : Shown G.p.readable 8 (0x5d0d40#64, 8) := gl.limitShown
        have limitOwn : Within S.I (0x5d0d40#64, 8) := gl.limit.own
        go_run
        go_keep pool' leads_medianTime (h := h') (l := l') lib.rt sort jumps header gl.coins.types
          gl.tables gl.globals with v₂ last ⟨wall, ext, -⟩
        · exact fun _ _ => rfl
        · exact ⟨found, (ite_eq_right (by simp)).symm⟩
        · exact fun _ _ => rfl
        have time := lock.time
        go_run
        rw [lock_clock small, ofInt_small (by rw [Nat.shiftLeft_eq]; omega)
          (by rw [Nat.shiftLeft_eq]; omega), ofInt_small (by omega) (by omega)]
        have height' := lock.height
        have value_ :
            sequenceLockStep (ancestorMedianTimePast l.length l) pair (x.input, height) =
            (pair.1, max pair.2 (medianTimePast (h' :: l') +
              (relativeLockValue x.input.sequence <<< 9 : Nat) - 1)) := by
          unfold sequenceLockStep
          rw [ite_eq_right (by simpa using on), ite_eq_left (by simpa using seconds)]
          rw [ancestorMedianTimePast, eq]
          rfl
        rw [value_] at next
        have all := same_all same bytes
        refine leads_branch (fun below => ?_) fun above => ?_
        · rw [max_eq_left below] at next
          refine next _ _ ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩,
            header⟩, now, pool', coins.same lib.maps fun s mem =>
              all s (List.mem_append_left _ mem)⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_⟩ all
              ?_ ?_ ?_ ?_ ?_
          all_goals simp only [↓readPut, readMemory]
          exact height'
        · go_run 0x12e
          rw [max_eq_right (by omega)] at next
          generalize (medianTimePast (h' :: l') : Int) +
            (relativeLockValue x.input.sequence <<< 9 : Nat) - 1 = z at *
          have stores : Changes [(a, 16)] last
              (Btcd.RiscV.storeLE 8 last a (BitVec.ofInt 64 z)) := by region
          have same' := pool'.same (w := [(a, 16)]) (by region) stores
          obtain ⟨now, pool''⟩ := now.commit pool' (stores.mono (by simp))
          clear stores
          replace all := same_all all same'
          refine next _ _ ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩,
            header⟩, now, pool'', coins.same lib.maps fun s mem =>
              all s (List.mem_append_left _ mem)⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_⟩ all
              ?_ ?_ ?_ ?_ ?_
          all_goals simp only [↓readPut, readMemory]
          exact height'
      by_cases zero : height = 0
      · subst zero
        rw [ite_eq_right (by decide)]
        go_run 0x202
        refine rest _ ?_ ?_ ?_ ?_ <;> simp only [↓readPut]
        all_goals assumption
      · have less : BitVec.ofNat 64 height + 18446744073709551615#64 =
            BitVec.ofNat 64 (height - 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add]
          simp only [BitVec.toNat_ofNat]
          omega
        have pos : 0 ≤ (BitVec.ofNat 64 (height - 1)).toInt := by
          rw [toInt_small (by omega)]
          omega
        rw [less, height_signed (by omega), ite_eq_left pos]
        refine rest _ ?_ ?_ ?_ ?_
        all_goals simp only [↓readPut]
        exact value'
  · go_run 0x12e
    refine next _ heap ⟨state'.code, now.cheaper (Nat.sub_le _ _), pool, coins⟩ kept' ?_
      (fun s mem _ _ => rfl) ?_ ?_ ?_ rfl rfl
    · unfold sequenceLockStep
      rw [ite_eq_left off]
      exact lock
    all_goals simp only [↓readPut]

end BtcLean.Impl.ISA.RV64.Chain
