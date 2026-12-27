import BtcLean.Impl.ISA.BlockRules.CoinLocks
import BtcLean.Impl.ISA.RV64.Chain.BtcdSequenceStep
import BtcLean.Impl.ISA.X86.Chain.BtcdMedianTime
import BtcLean.Impl.ISA.X86.Chain.BtcdSequenceNode
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.X86.Chain.Go.Then
import BtcLean.Impl.ISA.X86.Chain.LockBits
import BtcLean.Impl.ISA.X86.Chain.SequenceCode

/-!
  # The lock of one input in btcd's calcSequenceLock on x86-64

  Checked claims:
  * `leads_lockStep`: for an input and the height of its coin, the function changes the lock like
    `sequenceLockStep`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins ChainAt CoinMapView Given Now Pool same_all)
open BtcLean.Impl.ISA.RV64.Chain (SequenceLockAt median_small ofInt_small)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `calcSequenceLock` writes besides the maps. The lock is at `a`. -/
abbrev lockWrites (x a : Word) : List (Word × Nat) :=
  [(a, 16), (x + 18446744073709551384#64, 232), (x + 8#64, 40)]

/-- What it relies on. The view is at `v`. -/
abbrev lockHolds (x v a : Word) : List (Word × Nat) :=
  [(a, 16), (x + 18446744073709551384#64, 232), (x + 8#64, 40), (x, 8), (v, 8)]

/-- The state of `calcSequenceLock`. -/
structure LockState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v a : Word)
    (depth k : Nat) (p : Word) (bs : List Word) (txs : List Tx) (hs ks : List (Word × Nat))
    (t : CoinTable) (n : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : SequenceCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551384#64) depth (lockWrites x a) (lockHolds x v a)
    [(a, 16)] k heap
  /-- The function owns the coins and other ranges. -/
  pool : Pool G.base S A (x + 18446744073709551384#64) (lockHolds x v a) (hs ++ ks) heap
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n

/-- What the function keeps on its stack. The array of the inputs is at `d`. -/
structure LockKept (u : Nat → Word) (a p d : Word) (len upper : Nat) (m : Memory) : Prop where
  /-- The block. -/
  node : readLE m (u 4 + 16#64) 8 = u 3
  /-- The transaction. -/
  tx : readLE m (u 4 + 24#64) 8 = u 1
  /-- The view. -/
  view : readLE m (u 4 + 32#64) 8 = u 7
  /-- The lock. -/
  lock : readLE m (u 4 + 18446744073709551512#64) 8 = a
  /-- The number of inputs. -/
  count : readLE m (u 4 + 18446744073709551488#64) 8 = BitVec.ofNat 64 len
  /-- The array. -/
  list : readLE m (u 4 + 18446744073709551520#64) 8 = d
  /-- The height of the next block. -/
  upper : readLE m (u 4 + 18446744073709551468#64) 4 = BitVec.ofNat 64 upper
  /-- The map of the view. -/
  map : readLE m (u 7) 8 = p

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs ks : List (Word × Nat)} {cost depth k height n len upper D : Nat} {p a d : Word}
  {bs : List Word} {txs : List Tx} {t : CoinTable} {post : State → Prop} {h : BlockHeader}
  {l : List BlockHeader} {pair : Int × Int} {g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The height of the coin is in RDX, and RSI has the sequence number. -/
theorem leads_lockStep (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (deep : G.deep + 72 ≤ depth) (cheap : 3 * G.fee + 176 ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 40)] [(u 7, 8)] D cost) (big : 232 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40))
    (obj : Owned (reads G.p) (writes G.p) 8 (a, 16))
    (off : Away (a, 16) [(u 4 + 18446744073709551384#64, 232), (u 4 + 8#64, 40), (u 4, 8),
      (u 7, 8)])
    (node : ChainAt G.base S (u 3) (h :: l)) (some : l ≠ []) {x : TxIn}
    {q : Nat → Word} {heap : Memory}
    (state : LockState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) a depth k p bs txs hs ks t n heap)
    (kept : LockKept u a p d len upper heap) (lock : SequenceLockAt heap a pair)
    (mid : Midway G 224 u start q heap)
    (one : -1 ≤ pair.1 ∧ pair.1 < 2 ^ 31) (two : -1 ≤ pair.2 ∧ pair.2 < 2 ^ 33)
    (at2 : q 2 = BitVec.ofNat 64 height) (at6 : q 6 = BitVec.ofNat 64 x.sequence.toNat)
    (low : height + 65536 ≤ 2 ^ 31) (old : height ≤ l.length)
    (next : ∀ q g last, LockState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) a depth
        (k - (3 * G.fee + 176)) p bs txs hs ks t n last → LockKept u a p d len upper last →
      SequenceLockAt last a
        (sequenceLockStep (ancestorMedianTimePast l.length l) pair (x, height)) →
      Midway G 224 u start q last → (∀ s ∈ hs ++ ks, Same s heap last) → q 0 = a →
      readLE last (u 4 + 18446744073709551472#64) 8 =
        readLE heap (u 4 + 18446744073709551472#64) 8 →
      Leads G.p G.lib ⟨0x7a4356#64, q, g, last, fs⟩ post) :
    Leads G.p G.lib ⟨0x7a43f4#64, q, g, heap, fs⟩ post := by
  have state' := state
  have kept' := kept
  have mid' := mid
  obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, now, pool, coins⟩ := state
  obtain ⟨node_, tx_, view, lock_, count, list, upper_, map⟩ := kept
  delta lockWrites lockHolds at *
  have small : relativeLockValue x.sequence ≤ 65535 := by
    unfold relativeLockValue
    rw [UInt32.toNat_and]
    exact Nat.and_le_right
  have ready' := ready
  have own' := node.1.own
  have shown' : Shown (reads G.p) 8 (u 3, 120) := node.1.shown
  have at_ := node.1.height
  have low' := node.1.low
  xgo_resume 224
  xgo_run
  refine leads_branch (fun on => ?_) fun lift => ?_
  all_goals first | rw [bit_disable] at on | rw [bit_disable] at lift
  · xgo_run
    refine leads_branch (fun blocks => ?_) fun seconds => ?_
    all_goals first | rw [bit_seconds] at blocks | rw [bit_seconds] at seconds
    · xgo_run
      rw [lock_low, lock_word (by omega), lock_signed lock.height (by omega) (by omega),
        BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
      refine leads_branch (fun below => ?_) fun above => ?_
      · refine next _ _ heap ⟨state'.code, now.cheaper (Nat.sub_le _ _), pool, coins⟩ kept' ?_
          (by xgo_midway) (fun s mem _ _ => rfl) (by simp only [↓readPut]) rfl
        unfold sequenceLockStep
        rw [ite_eq_right (by simpa using on), ite_eq_right (by simpa using blocks)]
        rw [max_eq_left (by omega)]
        exact lock
      · xgo_run 374
        have stores : Changes [(a, 16)] heap (Btcd.RiscV.storeLE 4 heap (a + 8#64)
            (BitVec.setWidth 64 (BitVec.ofInt 32 (height + relativeLockValue x.sequence - 1)))) :=
          by region
        have same := pool.same (w := [(a, 16)]) (by region) stores
        obtain ⟨now, pool'⟩ := now.commit pool (stores.mono (by simp))
        refine next _ _ _ ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩,
          now.cheaper (Nat.sub_le _ _), pool', coins.same lib.maps fun s mem =>
            same s (List.mem_append_left _ mem)⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?sum
          (by xgo_midway) same ?_ ?_
        case sum =>
          unfold sequenceLockStep
          rw [ite_eq_right (by simpa using on), ite_eq_right (by simpa using blocks)]
          dsimp only
          rw [max_eq_right (by omega)]
          refine ⟨?_, ?_⟩
          · simp only [readMemory]
            exact lock.time
          · simp only [readMemory]
            rw [BitVec.ushiftRight_zero, narrow_wide, narrow_wide]
            exact lock_written (by omega) (by omega)
        all_goals simp only [↓readPut, readMemory]
    · xgo_run
      simp only [lock_low] at *
      rw [before_coin (by omega), narrow_ofNat, toInt_small32 (by omega),
        toInt_small32 (by omega), ite_eq_right (by omega), wide_small (by omega)]
      xgo_run 994
      refine leads_name (fun last => SequenceCode G last ∧
        Changes [(u 4 + 18446744073709551384#64, 232)] heap last ∧
        LockKept u a p d len upper last ∧ SequenceLockAt last a pair ∧
        readLE last (u 4 + 18446744073709551480#64) 8 =
          BitVec.ofNat 64 (relativeLockValue x.sequence) ∧
        readLE last (u 4 + 18446744073709551472#64) 8 =
          readLE heap (u 4 + 18446744073709551472#64) 8 ∧
        readLE last (u 4) 8 = readLE start (u 4) 8 ∧
        readLE last (u 4 + 18446744073709551608#64) 8 = u 5)
        ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, by region,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ ?onward
      case onward =>
        have still := now.world.still
        clear sigs scripts merkle sizes code connect header node_ tx_ view lock_ count list upper_
          map back saved
        intro last ⟨code, stores, kept, lock, value, index, back, saved⟩
        have same := pool.same (w := [(u 4 + 18446744073709551384#64, 232)]) (by region) stores
        obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
        clear stores still
        have still := now.world.still
        obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩ := code
        refine leads_lockAncestor connect still (t := height - 1) (l := h :: l) ?_ ?_ ?_ ?_
          fun v g found kept' forward => ?rest
        case rest =>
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
          have sp := kept' 4 (by simp)
          have bp := kept' 5 (by simp)
          have at14 := kept' 14 (by simp)
          have at46 := kept' 46 (by simp)
          have at47 := kept' 47 (by simp)
          simp only [↓readPut] at sp bp at14 at46 at47
          clear kept'
          have clock := median_small (h' :: l')
          xgo_run
          xgo_keep pool leads_medianTime (h := h') (l := l') lib.rt sort header gl.coins.types
            gl.tables gl.globals with v₂ last' ⟨wall, ext, -⟩
          · exact ⟨found, (ite_eq_right (by simp)).symm⟩
          have all := same_all same bytes
          obtain ⟨node_, tx_, view, lock_, count, list, upper_, map⟩ := kept
          have time := lock.time
          have height_ := lock.height
          have value_ : sequenceLockStep (ancestorMedianTimePast l.length l) pair (x, height) =
              (pair.1, max pair.2 (medianTimePast (h' :: l') +
                (relativeLockValue x.sequence <<< 9 : Nat) - 1)) := by
            unfold sequenceLockStep
            rw [ite_eq_right (by simpa using on), ite_eq_left (by simpa using seconds)]
            rw [ancestorMedianTimePast, eq]
            rfl
          rw [value_] at next
          xgo_run
          have shift : relativeLockValue x.sequence <<< 9 ≤ 65535 * 512 := by
            rw [Nat.shiftLeft_eq]
            omega
          rw [lock_seconds small, ofInt_small (by omega) (by omega),
            ofInt_small (by omega) (by omega)]
          refine leads_branch (fun below => ?_) fun above => ?_
          · rw [max_eq_left below] at next
            xgo_run 374
            refine next _ _ _ ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, now,
              pool, coins.same lib.maps fun s mem => all s (List.mem_append_left _ mem)⟩
              ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_⟩ (by xgo_midway) all ?_ ?_
            all_goals simp only [↓readPut, readMemory]
            exact height_
          · rw [max_eq_right (by omega)] at next
            xgo_run 374
            generalize (medianTimePast (h' :: l') : Int) +
              (relativeLockValue x.sequence <<< 9 : Nat) - 1 = z at *
            have stores : Changes [(a, 16)] last'
                (Btcd.RiscV.storeLE 8 last' a (BitVec.ofInt 64 z)) := by region
            have same' := pool.same (w := [(a, 16)]) (by region) stores
            obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
            clear stores
            replace all := same_all all same'
            refine next _ _ _ ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, now,
              pool, coins.same lib.maps fun s mem => all s (List.mem_append_left _ mem)⟩
              ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_⟩ (by xgo_midway) all ?_ ?_
            all_goals simp only [↓readPut, readMemory]
            exact height_
        · simp only [↓readPut]
          exact node
        · rw [List.length_cons]
          omega
        · simp only [↓readPut]
        · xgo_side
      all_goals simp only [readMemory]
      · exact lock.time
      · exact lock.height
  · xgo_run 374
    refine next _ _ heap ⟨state'.code, now.cheaper (Nat.sub_le _ _), pool, coins⟩ kept' ?_
      (by xgo_midway) (fun s mem _ _ => rfl) ?_ rfl
    · unfold sequenceLockStep
      rw [ite_eq_left lift]
      exact lock
    all_goals simp only [↓readPut]

end BtcLean.Impl.ISA.X86.Chain
