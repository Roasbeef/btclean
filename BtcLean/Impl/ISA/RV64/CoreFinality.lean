import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.RV64.FinalityDecode
import BtcLean.Impl.ISA.CoreHeap

/-!
  # Bitcoin Core's IsFinalTx on RV64

  AUIPC addresses the guard slot relative to the relocated symbol.
  The sequence loop increments a pointer by sizeof(CTxIn). The saved
  guard and link word are the only writes.

  Checked claims:
  * Every represented call retires C.JR x1 with the absolute lock-time
    verdict, the original link and stack pointer and the two stack stores.
-/

set_option maxRecDepth 8192

namespace BtcLean.Impl.ISA.RV64.CoreFinality

open BtcLean.Impl.Btcd BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.FinalityImages
open BtcLean.Impl.ISA.Core (Inputs)

variable {base : Word}

/-- The helper preserves all registers outside the argument registers,
the link and the stack pointer. The last two are checked separately. -/
def Kept (initial r : Nat → Word) : Prop :=
  ∀ j, j ≠ 1 → j ≠ 2 → (j < 10 ∨ 17 < j) → r j = initial j

/-- The return restores the link and stack pointer, preserves the
specified memory and supplies the full Boolean word in a0. -/
def Returned (initial : Nat → Word) (m : Memory) (b : Bool) (t : State) : Prop :=
  t.pc = initial 1 ∧ t.regs 1 = initial 1 ∧ t.regs 2 = initial 2 ∧
    t.regs 10 = (if b then 1 else 0) ∧ t.mem = m ∧ Kept initial t.regs

private theorem kept_write (initial r : Nat → Word) (d : Nat) (v : Word)
    (hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ (10 ≤ d ∧ d ≤ 17))
    (hk : Kept initial r) : Kept initial (put r d v) := by
  rcases hd with rfl | hd
  · exact hk
  intro j h1 h2 h
  have ne : j ≠ d := by omega
  simpa [put_apply, ne] using hk j h1 h2 h

local macro "preserve_regs" : tactic =>
  `(tactic|
    (repeat' apply kept_write _ _ _ _ (by decide)
     assumption))

private def Saved (initial r : Nat → Word) (m : Memory) : Prop :=
  Kept initial r ∧ r 2 + 32 = initial 2 ∧ readLE m (r 2 + 24) 8 = initial 1 ∧
    readLE m (r 2 + 8) 8 = readLE m (r 16) 8 ∧ initial 1 &&& ~~~1 = initial 1

private theorem saved_write (initial r : Nat → Word) (m : Memory) (d : Nat) (v : Word)
    (hd : d = 0 ∨ (10 ≤ d ∧ d ≤ 17 ∧ d ≠ 16))
    (hk : Saved initial r m) : Saved initial (put r d v) m := by
  rcases hd with rfl | hd
  · exact hk
  refine ⟨kept_write _ _ _ _ (by omega) hk.1, ?_⟩
  simpa [put_apply, show 2 ≠ d by omega, show 16 ≠ d by omega] using hk.2

local macro "preserve_frame" : tactic =>
  `(tactic|
    (repeat' apply saved_write _ _ _ _ _ (by decide)
     assumption))

private theorem finish (r initial : Nat → Word) (m : Memory) (b : Bool)
    (hm : Text.Mapped base coreRV64 m) (saved : Saved initial r m)
    (value : r 10 = if b then 1 else 0) :
    FinishesC ⟨base + 84, r, m⟩ (Returned initial m b) := by
  obtain ⟨kept, stack, link, canary, ra⟩ := saved
  rv_block hm
  rw [canary, BitVec.xor_self]
  erw [ite_eq_right (by decide : ((0 : Word) != 0) ≠ true)]
  rv_block hm
  rw [link]
  exact ⟨ra, rfl, stack, value, rfl, by dsimp only; preserve_regs⟩

private theorem seq_eq (x : BitVec 32) :
    (((x.zeroExtend 64).truncate 32).signExtend 64 == (-1 : Word)) =
      decide (x = 0xffffffff) := by bv_decide

private theorem loop (x : BitVec 32) (xs : List (BitVec 32))
    (r initial : Nat → Word) (m : Memory)
    (hm : Text.Mapped base coreRV64 m) (saved : Saved initial r m)
    (minus : r 12 = -1) (inputs : Inputs m (r 15) (r 13) (x :: xs)) :
    FinishesC ⟨base + 76, r, m⟩ (Returned initial m (scanSequences (x :: xs)).2) := by
  induction xs generalizing r x with
  | _ =>
    obtain ⟨_live, field, tail⟩ := inputs.next
    rv_block hm
    rw [field, minus, seq_eq, scanSequences]
    by_cases final : x = 0xffffffff
    · rw [decide_eq_true final, ite_eq_left rfl, ite_eq_left final]
      rv_block hm
      first
      | rw [beq_iff_eq.mpr tail.empty, ite_eq_left rfl]
        rv_block hm
        apply finish _ _ _ _ hm
        · preserve_frame
        · rfl
      | rename_i y ys ih
        rw [beq_eq_false_iff_ne.mpr tail.next.1, ite_eq_right (by decide : false ≠ true)]
        exact ih y _ (by preserve_frame) minus tail
    · rw [decide_eq_false final, ite_eq_right (by decide : false ≠ true), ite_eq_right final]
      rv_block hm 84
      apply finish _ _ _ _ hm
      · preserve_frame
      · rfl

private theorem scan (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (hm : Text.Mapped base coreRV64 m) (saved : Saved initial r m)
    (one : r 10 = 1)
    (inputs : Inputs m (readLE m (r 14) 8) (readLE m (r 14 + 8) 8) xs) :
    FinishesC ⟨base + 56, r, m⟩ (Returned initial m (scanSequences xs).2) := by
  rv_block hm
  cases xs with
  | nil =>
    rw [beq_iff_eq.mpr inputs.empty, ite_eq_left rfl]
    exact finish _ _ _ _ hm (by preserve_frame) one
  | cons x xs =>
    rw [beq_eq_false_iff_ne.mpr inputs.next.1, ite_eq_right (by decide : false ≠ true)]
    rv_block hm
    exact loop x xs _ _ _ hm (by preserve_frame) rfl inputs

private theorem compareCutoff (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (hm : Text.Mapped base coreRV64 m) (saved : Saved initial r m)
    (inputs : Inputs m (readLE m (r 14) 8) (readLE m (r 14 + 8) 8) xs) :
    FinishesC ⟨base + 50, r, m⟩ (Returned initial m
      (if (r 17).toInt < (r 12).toInt then true else (scanSequences xs).2)) := by
  rv_block hm
  by_cases passed : (r 17).toInt < (r 12).toInt
  · simp only [passed, decide_true, ite_true]
    apply finish _ _ _ _ hm
    · preserve_frame
    · rfl
  · simp only [passed, decide_false, Bool.false_eq_true, ite_false]
    exact scan xs _ _ _ hm (by preserve_frame) rfl inputs

private theorem high_lock (x : BitVec 32) :
    (499999999 : Word).toNat < (x.signExtend 64).toNat ↔
      ¬ (x.toNat : Int) < 500000000 := by
  have h : (499999999 : Word) < x.signExtend 64 ↔ ¬ x < 500000000 := by bv_decide
  rw [← BitVec.lt_def, h, BitVec.lt_def]
  change (¬ x.toNat < 500000000) ↔ _
  omega

private theorem shifted (x : BitVec 32) :
    (x.signExtend 64 <<< 32) >>> 32 = x.zeroExtend 64 := by bv_decide

private theorem choose (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (lock height : BitVec 32) (hm : Text.Mapped base coreRV64 m)
    (saved : Saved initial r m) (held : r 15 = lock.signExtend 64)
    (heightRep : r 11 = BitVec.ofInt 64 height.toInt)
    (inputs : Inputs m (readLE m (r 14) 8) (readLE m (r 14 + 8) 8) xs) :
    FinishesC ⟨base + 28, r, m⟩ (Returned initial m
      (if (lock.zeroExtend 64).toInt <
        (if (lock.toNat : Int) < 500000000 then BitVec.ofInt 64 height.toInt else r 12).toInt
        then true else (scanSequences xs).2)) := by
  rv_block hm
  rw [held, shifted]
  change FinishesC ⟨(if decide ((499999999 : Word).toNat < (lock.signExtend 64).toNat)
    then _ else _), _, _⟩ _
  by_cases low : (lock.toNat : Int) < 500000000
  · have lt := mt (high_lock lock).mp (not_not.mpr low)
    rw [decide_eq_false lt, ite_eq_right (by decide : false ≠ true), ite_eq_left low, ← heightRep]
    rv_block hm 50
    exact compareCutoff xs _ _ _ hm (by preserve_frame) inputs
  · rw [decide_eq_true ((high_lock lock).mpr low), ite_eq_left rfl, ite_eq_right low]
    exact compareCutoff xs _ _ _ hm (by preserve_frame) inputs

private theorem check (lock height : BitVec 32) (xs : List (BitVec 32))
    (r initial : Nat → Word) (m : Memory)
    (hm : Text.Mapped base coreRV64 m) (saved : Saved initial r m)
    (held : r 15 = lock.signExtend 64) (heightRep : r 11 = BitVec.ofInt 64 height.toInt)
    (inputs : Inputs m (readLE m (r 10) 8) (readLE m (r 10 + 8) 8) xs) :
    FinishesC ⟨base + 20, r, m⟩ (Returned initial m (finality lock height (r 12) xs)) := by
  rv_block hm
  rw [held, finality]
  by_cases zero : lock = 0
  · subst lock
    rw [ite_eq_left (by decide), ite_eq_left rfl]
    exact finish _ _ _ _ hm (by preserve_frame) rfl
  · have ne : lock.signExtend 64 ≠ 0 := by bv_decide
    rw [beq_eq_false_iff_ne.mpr ne, ite_eq_right (by decide : false ≠ true),
      ite_eq_right zero, Core.widen]
    exact choose xs _ _ _ lock height hm (by preserve_frame) held heightRep inputs

/-- The relocated GOT entry addressed by the AUIPC and LD pair. -/
def guardAddress (base : Word) (m : Memory) : Word :=
  readLE m (base + 0x9d62b2) 8

/-- The function stores the original link and then a copy of the guard. -/
def stores (base : Word) (r : Nat → Word) (m : Memory) : Memory :=
  store64 (store64 m (r 2 + (-8)) (r 1)) (r 2 + (-24)) (readLE m (guardAddress base m) 8)

/-- At any relocation, the linked code executes the strict cutoff and
sequence scan, retires C.JR x1 and writes just the saved link and guard. -/
theorem executesFinality (base : Word) (r : Nat → Word) (m : Memory)
    (lock height : BitVec 32) (xs : List (BitVec 32))
    (mapped : Text.Mapped base coreRV64 m)
    (apart : DisjointRead (r 2 + (-32)) 32 base coreRV64.size)
    (guard : DisjointRead (r 2 + (-32)) 32 (guardAddress base m) 8)
    (heap : Core.Heap m (r 2 + (-32)) 32 (r 10) lock xs)
    (ra : r 1 &&& ~~~1 = r 1) (heightRep : r 11 = BitVec.ofInt 64 height.toInt) :
    FinishesC ⟨base, r, m⟩ (Returned r (stores base r m) (finality lock height (r 12) xs)) := by
  let sp := r 2 + (-32)
  let addr := guardAddress base m
  let first := store64 m (r 2 + (-8)) (r 1)
  let out := stores base r m
  have linkAt : sp + 24 = r 2 + (-8) := by unfold sp; rw [BitVec.add_assoc]; rfl
  have copyAt : sp + 8 = r 2 + (-24) := by unfold sp; rw [BitVec.add_assoc]; rfl
  have fields : ∀ a n, DisjointRead sp 32 a n →
      Apart (r 2 + (-8)) a n ∧ Apart (r 2 + (-24)) a n := by
    intro a n safe
    rw [← linkAt, ← copyAt]
    exact ⟨safe.storeField 24 8 (by decide), safe.storeField 8 8 (by decide)⟩
  have hm : Text.Mapped base coreRV64 first :=
    mapped.afterStore 8 _ (fields _ _ apart).1
  have hm' : Text.Mapped base coreRV64 out :=
    hm.afterStore 8 _ (fields _ _ apart).2
  have same : ∀ a n, DisjointRead sp 32 a n → readLE out a n = readLE m a n :=
    fun a n safe => ((fields a n safe).2.read_store first _).trans
      ((fields a n safe).1.read_store m _)
  have inputs := (heap.after same).2
  have load : readLE first addr 8 = readLE m addr 8 := (fields _ _ guard).1.read_store m _
  have saved : readLE out (sp + 24) 8 = r 1 := by
    have sep : Apart (r 2 + (-24)) (sp + 24) 8 := by
      rw [← copyAt]
      exact DisjointRead.atOffsets _ (by decide)
    exact (sep.read_store first _).trans (by rw [linkAt]; exact readLE_store64 ..)
  have canary : readLE out (sp + 8) 8 = readLE out addr 8 := by
    rw [copyAt, same _ _ guard]
    exact readLE_store64 ..
  change FinishesC ⟨base, r, m⟩ (Returned r out _)
  conv => lhs; arg 1; rw [← BitVec.add_zero base]
  rv_block mapped
  rw [heap.lockTime]
  rv_block hm
  erw [load]
  change FinishesC ⟨base + 20, _, out⟩ (Returned r out (finality lock height (r 12) xs))
  refine check lock height xs _ r out hm' ?_ ?_ ?_ ?_
  · refine ⟨?_, ?_, saved, canary, ra⟩
    · have h : Kept r r := fun _ _ _ _ => rfl
      preserve_regs
    · change (r 2 + (-32)) + 32 = r 2
      rw [BitVec.add_neg_eq_sub, BitVec.sub_add_cancel]
  · change ((lock.zeroExtend 64).truncate 32).signExtend 64 = lock.signExtend 64
    simp [BitVec.truncate, BitVec.zeroExtend]
  · exact heightRep
  · exact inputs

/-- At the loader's bias, the pinned RV64 IsFinalTx returns the Lean
absolute lock-time verdict for either clock on every represented input. -/
theorem returns_isFinalTx (bias : Word) (body : TxBody) (ctx : TxContext)
    (clock : LockTimeClock) (r : Nat → Word) (m : Memory) (height : BitVec 32)
    (mapped : Text.Mapped (bias + coreRV64Entry) coreRV64 m)
    (apart : DisjointRead (r 2 + (-32)) 32 (bias + coreRV64Entry) coreRV64.size)
    (guard : DisjointRead (r 2 + (-32)) 32 (guardAddress (bias + coreRV64Entry) m) 8)
    (heap : Core.Heap m (r 2 + (-32)) 32 (r 10) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)))
    (ra : r 1 &&& ~~~1 = r 1) (abi : r 11 = BitVec.ofInt 64 height.toInt)
    (heightRep : height.toInt = (ctx.height : Int))
    (timeRep : (r 12).toInt = (ctx.timeFor clock : Int)) :
    FinishesC ⟨bias + coreRV64Entry, r, m⟩
      (Returned r (stores (bias + coreRV64Entry) r m) (body.isLockTimeSatisfied clock ctx)) := by
  rw [← finality_eq_isLockTimeSatisfied body ctx clock _ _ heightRep timeRep]
  exact executesFinality _ _ _ _ _ _ mapped apart guard heap ra abi

end BtcLean.Impl.ISA.RV64.CoreFinality
