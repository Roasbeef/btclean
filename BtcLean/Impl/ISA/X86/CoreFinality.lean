import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.X86.Boundaries
import BtcLean.Impl.ISA.CoreAccess

/-!
  # Bitcoin Core's IsFinalTx on x86-64

  The stack guard comes from the FS-relative slot at offset 40.
  A conditional move selects the sign-extended height or the supplied
  time. The input vector uses the same element layout as RV64.

  Checked claims:
  * Every represented call retires RET with the absolute lock-time
    verdict, restores the caller's stack and writes only the guard copy.
  * Given the code, stack, guard and transaction permissions, each
    memory access is checked on the same execution path.
-/

set_option maxRecDepth 8192

namespace BtcLean.Impl.ISA.X86.CoreFinality

open BtcLean.Impl.Btcd BtcLean.Impl.ISA.FinalityImages
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead Apart readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core (Inputs)

open BtcLean.Impl.ISA.RV64 (Permissions)

variable {base : Word} {mode : Option Permissions}

/-- Only RAX, RCX, RDX, RSP, RSI and R8 can change. -/
def Kept (initial r : Nat → Word) : Prop :=
  ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 4 → j ≠ 6 → j ≠ 8 → r j = initial j

/-- RET pops the original caller address and returns the full Boolean
word. The specified memory and FS base survive the epilogue. -/
def Returned (initial : Nat → Word) (ra fs : Word) (m : Memory) (b : Bool) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 4 = initial 4 + 8 ∧ t.regs 0 = (if b then 1 else 0) ∧
    t.mem = m ∧ t.fsBase = fs ∧ Kept initial t.regs

private theorem kept_write (initial r : Nat → Word) (d : Nat) (v : Word)
    (hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8)
    (hk : Kept initial r) : Kept initial (put r d v) := by
  intro j h0 h1 h2 h4 h6 h8
  have ne : j ≠ d := by omega
  simpa [put_apply, ne] using hk j h0 h1 h2 h4 h6 h8

local macro "preserve_regs" : tactic =>
  `(tactic|
    (repeat' apply kept_write _ _ _ _ (by decide)
     assumption))

private def Saved (mode : Option Permissions) (initial r : Nat → Word) (ra fs : Word)
    (m : Memory) : Prop :=
  Kept initial r ∧ r 4 + 24 = initial 4 ∧ readLE m (initial 4) 8 = ra ∧
    readLE m (r 4 + 8) 8 = readLE m (fs + 40) 8 ∧
    Need mode (fun p => UserSpan p.readable (r 4 + 8) 8 ∧ UserSpan p.readable (fs + 40) 8 ∧
      UserSpan p.readable (initial 4) 8 ∧ ra.toNat < 2 ^ 47)

private theorem saved_write (initial r : Nat → Word) (ra fs : Word) (m : Memory)
    (d : Nat) (v : Word) (hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 6 ∨ d = 8)
    (hk : Saved mode initial r ra fs m) : Saved mode initial (put r d v) ra fs m := by
  refine ⟨kept_write _ _ _ _ (by omega) hk.1, ?_⟩
  simpa [put_apply, show 4 ≠ d by omega] using hk.2

local macro "preserve_frame" : tactic =>
  `(tactic|
    (repeat' apply saved_write _ _ _ _ _ _ _ (by decide)
     assumption))

variable {ra fs : Word}

private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w
private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

private theorem finish (r initial : Nat → Word) (m : Memory) (f : Flags) (b : Bool)
    (hm : Mapped base coreAMD64 m)
    (ex : Need mode (fun p => UserSpan p.executable base coreAMD64.size))
    (saved : Saved mode initial r ra fs m)
    (value : r 1 = if b then 1 else 0) :
    RunToRet mode ⟨base + 89, r, f, m, fs⟩ (Returned initial ra fs m b) := by
  obtain ⟨kept, stack, link, canary, reads⟩ := saved
  simp only [Need.and] at reads
  x86_block hm
  simp only [zeroAdd, canary]
  refine ⟨reads.1, reads.2.1, ?_⟩
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
  x86_block hm
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, by dsimp only; preserve_regs⟩
  · rw [stack]
    exact reads.2.2.1
  · rw [stack, link]
    exact reads.2.2.2
  · exact (congrArg (fun a => readLE m a 8) stack).trans link
  · change r 4 + (24 + 8) = _
    simpa only [BitVec.add_assoc] using congrArg (· + (8 : Word)) stack
  · change ((r 1).truncate 32).zeroExtend 64 = _
    rw [value]
    cases b <;> rfl

private theorem seq_eq (x : BitVec 32) :
    (((x.zeroExtend 64).truncate 32).zeroExtend 64 == ((-1 : Word).truncate 32).zeroExtend 64) =
      decide (x = 0xffffffff) := by bv_decide

private theorem loop (x : BitVec 32) (xs : List (BitVec 32))
    (r initial : Nat → Word) (m : Memory) (f : Flags)
    (hm : Mapped base coreAMD64 m)
    (ex : Need mode (fun p => UserSpan p.executable base coreAMD64.size))
    (saved : Saved mode initial r ra fs m)
    (inputs : Inputs m (r 0) (r 2) (x :: xs))
    (seq : Need mode (fun p => Core.Sequences (UserSpan p.readable) (r 0) (x :: xs))) :
    RunToRet mode ⟨base + 81, r, f, m, fs⟩
      (Returned initial ra fs m (scanSequences (x :: xs)).2) := by
  induction xs generalizing r x f with
  | _ =>
    obtain ⟨_live, field, tail⟩ := inputs.next
    x86_block hm
    simp only [zeroAdd, field, seq_eq]
    refine ⟨fun p h => (seq p h).1, ?_⟩
    rw [scanSequences]
    by_cases final : x = 0xffffffff
    · rw [decide_eq_true final, ite_eq_left rfl, ite_eq_left final]
      x86_block hm
      first
      | rw [beq_iff_eq.mpr tail.empty, ite_eq_left rfl]
        x86_block hm
        exact finish _ _ _ _ _ hm ex (by preserve_frame) rfl
      | rename_i y ys ih
        rw [beq_eq_false_iff_ne.mpr tail.next.1, ite_eq_right (by decide : false ≠ true)]
        exact ih y _ _ (by preserve_frame) tail (fun p h => (seq p h).2)
    · rw [decide_eq_false final, ite_eq_right (by decide : false ≠ true), ite_eq_right final]
      x86_block hm 89
      exact finish _ _ _ _ _ hm ex (by preserve_frame) rfl

private theorem scan (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory) (f : Flags)
    (hm : Mapped base coreAMD64 m)
    (ex : Need mode (fun p => UserSpan p.executable base coreAMD64.size))
    (saved : Saved mode initial r ra fs m) (one : r 1 = 1)
    (inputs : Inputs m (readLE m (r 7) 8) (readLE m (r 7 + 8) 8) xs)
    (fields : Need mode (fun p => Core.VectorAccess (UserSpan p.readable) m (r 7) xs)) :
    RunToRet mode ⟨base + 54, r, f, m, fs⟩ (Returned initial ra fs m (scanSequences xs).2) := by
  x86_block hm
  simp only [zeroAdd, addZero]
  simp only [Core.VectorAccess, Need.and] at fields
  refine ⟨fields.1, fields.2.1, ?_⟩
  cases xs with
  | nil =>
    rw [beq_iff_eq.mpr inputs.empty, ite_eq_right (by decide : (!true) ≠ true)]
    x86_block hm
    exact finish _ _ _ _ _ hm ex (by preserve_frame) one
  | cons x xs =>
    rw [beq_eq_false_iff_ne.mpr inputs.next.1, ite_eq_left (by decide : (!false) = true)]
    exact loop x xs _ _ _ _ hm ex (by preserve_frame) inputs fields.2.2

private theorem compareCutoff (xs : List (BitVec 32)) (r initial : Nat → Word)
    (m : Memory) (f : Flags)
    (hm : Mapped base coreAMD64 m)
    (ex : Need mode (fun p => UserSpan p.executable base coreAMD64.size))
    (saved : Saved mode initial r ra fs m) (one : r 1 = 1)
    (inputs : Inputs m (readLE m (r 7) 8) (readLE m (r 7 + 8) 8) xs)
    (fields : Need mode (fun p => Core.VectorAccess (UserSpan p.readable) m (r 7) xs)) :
    RunToRet mode ⟨base + 49, r, f, m, fs⟩ (Returned initial ra fs m
      (if (r 8).toInt < (r 2).toInt then true else (scanSequences xs).2)) := by
  x86_block hm
  by_cases passed : (r 8).toInt < (r 2).toInt
  · simp only [passed, decide_true, ite_true]
    exact finish _ _ _ _ true hm ex saved one
  · simp only [passed, decide_false, Bool.false_eq_true, ite_false]
    exact scan xs _ _ _ _ hm ex saved one inputs fields

private theorem narrow (x : BitVec 32) :
    ((x.zeroExtend 64).truncate 32).zeroExtend 64 = x.zeroExtend 64 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

private theorem choose (xs : List (BitVec 32)) (r initial : Nat → Word)
    (m : Memory) (f : Flags) (lock : BitVec 32)
    (hm : Mapped base coreAMD64 m)
    (ex : Need mode (fun p => UserSpan p.executable base coreAMD64.size))
    (saved : Saved mode initial r ra fs m)
    (one : r 1 = 1) (held : r 0 = lock.zeroExtend 64)
    (inputs : Inputs m (readLE m (r 7) 8) (readLE m (r 7 + 8) 8) xs)
    (fields : Need mode (fun p => Core.VectorAccess (UserSpan p.readable) m (r 7) xs)) :
    RunToRet mode ⟨base + 34, r, f, m, fs⟩ (Returned initial ra fs m
      (if (lock.zeroExtend 64).toInt <
        (if (lock.toNat : Int) < 500000000 then BitVec.ofInt 64 ((r 6).truncate 32).toInt
        else r 2).toInt then true else (scanSequences xs).2)) := by
  have hnat : (lock.zeroExtend 64).toNat = lock.toNat :=
    BitVec.toNat_setWidth_of_le (by decide)
  x86_block hm 49
  simp only [held, narrow, hnat,
    show (((500000000 : Word).truncate 32).zeroExtend 64).toNat = 500000000 from rfl]
  by_cases low : (lock.toNat : Int) < 500000000
  · have lt : lock.toNat < 500000000 := by omega
    rw [ite_eq_left low]
    simp only [decide_eq_true lt, ite_true]
    exact compareCutoff xs _ _ _ _ hm ex (by preserve_frame) one inputs fields
  · have ge : ¬ lock.toNat < 500000000 := by omega
    rw [ite_eq_right low]
    simp only [decide_eq_false ge, Bool.false_eq_true, ite_false]
    exact compareCutoff xs _ _ _ _ hm ex (by preserve_frame) one inputs fields

private theorem check (lock : BitVec 32) (xs : List (BitVec 32))
    (r initial : Nat → Word) (m : Memory) (f : Flags)
    (hm : Mapped base coreAMD64 m)
    (ex : Need mode (fun p => UserSpan p.executable base coreAMD64.size))
    (saved : Saved mode initial r ra fs m)
    (readLock : Need mode (fun p => UserSpan p.readable (r 7 + 52) 4))
    (one : r 1 = 1) (field : readLE m (r 7 + 52) 4 = lock.zeroExtend 64)
    (inputs : Inputs m (readLE m (r 7) 8) (readLE m (r 7 + 8) 8) xs)
    (fields : Need mode (fun p => Core.VectorAccess (UserSpan p.readable) m (r 7) xs)) :
    RunToRet mode ⟨base + 27, r, f, m, fs⟩ (Returned initial ra fs m
      (finality lock ((r 6).truncate 32) (r 2) xs)) := by
  x86_block hm
  simp only [zeroAdd, field, narrow]
  refine ⟨readLock, ?_⟩
  unfold finality
  by_cases zero : lock = 0
  · subst lock
    rw [ite_eq_left (by decide), ite_eq_left rfl]
    exact finish _ _ _ _ _ hm ex (by preserve_frame) one
  · have ne : lock.zeroExtend 64 ≠ 0 := by bv_decide
    rw [beq_eq_false_iff_ne.mpr ne, ite_eq_right (by decide : false ≠ true),
      ite_eq_right zero, Core.widen]
    exact choose xs _ _ _ _ lock hm ex (by preserve_frame) one rfl inputs fields

/-- The helper saves the stack guard at RSP minus 16 before checking
the transaction. -/
def stores (r : Nat → Word) (m : Memory) (fs : Word) : Memory :=
  store64 m (r 4 - 24 + 8) (readLE m (fs + 40) 8)

/-- The loader and caller provide the code, guard and frame accesses
and the readable fields of the represented transaction. -/
def Access (p : Permissions) (base : Word) (r : Nat → Word) (m : Memory) (fs : Word)
    (xs : List (BitVec 32)) : Prop :=
  UserSpan p.executable base coreAMD64.size ∧
    UserSpan p.readable (fs + 40) 8 ∧ UserSpan p.writable (r 4 - 24 + 8) 8 ∧
    UserSpan p.readable (r 4 - 24 + 8) 8 ∧ UserSpan p.readable (r 4) 8 ∧
    (readLE m (r 4) 8).toNat < 2 ^ 47 ∧ Core.TransactionAccess (UserSpan p.readable) m (r 7) xs

private theorem runFinality (base : Word) (r : Nat → Word) (m : Memory) (fs : Word) (f : Flags)
    (lock : BitVec 32) (xs : List (BitVec 32))
    (mapped : Mapped base coreAMD64 m)
    (apart : DisjointRead (r 4 - 24) 24 base coreAMD64.size)
    (guard : DisjointRead (r 4 - 24) 24 (fs + 40) 8)
    (heap : Core.Heap m (r 4 - 24) 24 (r 7) lock xs)
    (access : Need mode (fun p => Access p base r m fs xs)) :
    RunToRet mode ⟨base, r, f, m, fs⟩ (Returned r (readLE m (r 4) 8) fs (stores r m fs)
      (finality lock ((r 6).truncate 32) (r 2) xs)) := by
  simp only [Access, Need.and] at access
  obtain ⟨ex, guardRead, saveGuard, readGuard, readLink, pc, tx⟩ := access
  let out := stores r m fs
  have hm : Mapped base coreAMD64 out :=
    mapped.afterStore 8 _ (apart.storeField 8 8 (by decide))
  have same : ∀ a n, DisjointRead (r 4 - 24) 24 a n → readLE out a n = readLE m a n :=
    fun _ _ safe => (safe.storeField 8 8 (by decide)).read_store m _
  obtain ⟨field, inputs⟩ := heap.after same
  have caller : DisjointRead (r 4 - 24) 24 (r 4) 8 := by
    have sep : DisjointRead (r 4 + (-24)) 24 (r 4 + 0) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rwa [BitVec.add_neg_eq_sub, addZero] at sep
  have canary : readLE out (r 4 - 24 + 8) 8 = readLE out (fs + 40) 8 := by
    rw [same _ _ guard]
    exact readLE_store64 ..
  rw [← BitVec.add_zero base]
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨guardRead, saveGuard, ?_⟩
  refine check lock xs _ r out _ hm ex ?_ (fun p h => (tx p h).1) rfl field inputs
    (fun p h => ((tx p h).after heap same).2)
  refine ⟨?_, ?_, same _ _ caller, canary, ?_⟩
  · have h : Kept r r := fun _ _ _ _ _ _ _ => rfl
    preserve_regs
  · exact BitVec.sub_add_cancel _ _
  · exact fun p h => ⟨readGuard p h, guardRead p h, readLink p h, pc p h⟩

/-- The relocated code reads its guard from FS, writes the guard copy,
scans the inputs when necessary and returns to the original caller. -/
theorem executesFinality (base : Word) (r : Nat → Word) (m : Memory) (fs : Word) (f : Flags)
    (lock : BitVec 32) (xs : List (BitVec 32))
    (mapped : Mapped base coreAMD64 m)
    (apart : DisjointRead (r 4 - 24) 24 base coreAMD64.size)
    (guard : DisjointRead (r 4 - 24) 24 (fs + 40) 8)
    (heap : Core.Heap m (r 4 - 24) 24 (r 7) lock xs) :
    Finishes ⟨base, r, f, m, fs⟩ (Returned r (readLE m (r 4) 8) fs (stores r m fs)
      (finality lock ((r 6).truncate 32) (r 2) xs)) := by
  apply runFinality (mode := none) base r m fs f lock xs mapped apart guard heap
  intro _ h
  cases h

/-- At the loader's bias, the pinned x86-64 IsFinalTx returns the Lean
absolute lock-time verdict for either clock on every represented input. -/
theorem returns_isFinalTx (bias : Word) (body : TxBody) (ctx : TxContext)
    (clock : LockTimeClock) (r : Nat → Word) (m : Memory) (fs : Word) (f : Flags)
    (mapped : Mapped (bias + coreAMD64Entry) coreAMD64 m)
    (apart : DisjointRead (r 4 - 24) 24 (bias + coreAMD64Entry) coreAMD64.size)
    (guard : DisjointRead (r 4 - 24) 24 (fs + 40) 8)
    (heap : Core.Heap m (r 4 - 24) 24 (r 7) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)))
    (heightRep : ((r 6).truncate 32).toInt = (ctx.height : Int))
    (timeRep : (r 2).toInt = (ctx.timeFor clock : Int)) :
    Finishes ⟨bias + coreAMD64Entry, r, f, m, fs⟩
      (Returned r (readLE m (r 4) 8) fs (stores r m fs) (body.isLockTimeSatisfied clock ctx)) := by
  rw [← finality_eq_isLockTimeSatisfied body ctx clock _ _ heightRep timeRep]
  exact executesFinality _ _ _ _ _ _ _ mapped apart guard heap

/-- Given the mapped guard, stack and transaction permissions, the linked
helper returns the Lean verdict with all accesses checked. -/
theorem checked_isFinalTx (p : Permissions) (bias : Word)
    (body : TxBody) (ctx : TxContext)
    (clock : LockTimeClock) (r : Nat → Word) (m : Memory) (fs : Word) (f : Flags)
    (mapped : Mapped (bias + coreAMD64Entry) coreAMD64 m)
    (apart : DisjointRead (r 4 - 24) 24 (bias + coreAMD64Entry) coreAMD64.size)
    (guard : DisjointRead (r 4 - 24) 24 (fs + 40) 8)
    (heap : Core.Heap m (r 4 - 24) 24 (r 7) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)))
    (access : Access p (bias + coreAMD64Entry) r m fs
      (body.inputs.val.map (·.sequence.toBitVec)))
    (heightRep : ((r 6).truncate 32).toInt = (ctx.height : Int))
    (timeRep : (r 2).toInt = (ctx.timeFor clock : Int)) :
    Returns p ⟨bias + coreAMD64Entry, r, f, m, fs⟩
      (Returned r (readLE m (r 4) 8) fs (stores r m fs) (body.isLockTimeSatisfied clock ctx)) := by
  rw [← finality_eq_isLockTimeSatisfied body ctx clock _ _ heightRep timeRep]
  exact runFinality (mode := some p) _ _ _ _ _ _ _ mapped apart guard heap (Need.some.mpr access)

end BtcLean.Impl.ISA.X86.CoreFinality
