import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.X86.Boundaries
import BtcLean.Impl.ISA.InputAccess
import BtcLean.Impl.Btcd.RiscV.Heap
import BtcLean.Impl.Btcd.Refinement

/-!
  # Transaction finality in the linked btcd x86-64 helper

  The indexed load scales RAX by eight to traverse the Go input pointer slice.
  The invariant relates that address to the remaining sequence list. We split
  on the clock representation before the common cutoff comparison.

  Checked claims:
  * The linked helper returns the absolute lock-time verdict after a finite
    number of steps with the expected spill and register effects.
  * With permissions on the code, stack slots and transaction fields,
    all accesses stay inside these regions. Each control transfer
    lands at a canonical user address.
-/

set_option maxRecDepth 8192

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.Btcd BtcLean.Impl.ISA.FinalityImages
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Heap Slots Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- All integer registers except RAX, RCX, RDX, RBX, RSP, RSI and RDI
have their initial value. RSP is specified separately by the return rule. -/
def CallerKept (initial current : Nat → Word) : Prop :=
  ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 4 → j ≠ 6 → j ≠ 7 → current j = initial j

/-- The full Boolean word is in RAX. RET consumes the caller's saved address,
preserves the specified memory and FS base and restores the caller's stack. -/
def Returned (initial : Nat → Word) (fs : Word) (mem : Memory) (b : Bool) (s : State) : Prop :=
  s.pc = readLE mem (initial 4) 8 ∧ s.regs 4 = initial 4 + 8 ∧
    s.regs 0 = (if b then 1 else 0) ∧ s.mem = mem ∧ s.fsBase = fs ∧ CallerKept initial s.regs

private theorem kept_write (initial r : Nat → Word) (d : Nat) (v : Word)
    (hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 7)
    (hk : CallerKept initial r) : CallerKept initial (put r d v) := by
  intro j h0 h1 h2 h3 h4 h6 h7
  have ne : j ≠ d := by omega
  simpa [put_apply, ne] using hk j h0 h1 h2 h3 h4 h6 h7

local macro "preserve_regs" : tactic =>
  `(tactic|
    (repeat' apply kept_write _ _ _ _ (by decide)
     assumption))

variable {base : Word} {mode : Option Permissions}

private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w
private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

private theorem stride (v : Word) : (v + 1) <<< 3 = (v <<< 3) + 8 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]
  rfl

private theorem narrow (x : BitVec 32) :
    ((x.zeroExtend 64).truncate 32).zeroExtend 64 = x.zeroExtend 64 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

private theorem final_seq (x : BitVec 32) :
    (x.zeroExtend 64 == ((-1 : Word).truncate 32).zeroExtend 64) =
      decide (x = 0xffffffff) := by
  change (x.zeroExtend 64 == (0xffffffff : BitVec 32).zeroExtend 64) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg (BitVec.truncate 32) h
    simpa [BitVec.truncate, BitVec.zeroExtend] using this
  · rintro rfl
    rfl

private theorem loop (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (fs : Word) (f : Flags) (hm : Mapped base btcdAMD64 m)
    (hk : CallerKept initial r) (sp : r 4 = initial 4)
    (hi : 0 ≤ (r 0).toInt)
    (hlen : (r 2).toInt = (r 0).toInt + (xs.length : Int))
    (slots : Slots m (r 1 + (r 0 <<< 3)) xs)
    (ex : Need mode (fun p => UserSpan p.executable base btcdAMD64.size))
    (link : Need mode (fun p => UserSpan p.readable (initial 4) 8))
    (caller : Need mode (fun _ => (readLE m (initial 4) 8).toNat < 2 ^ 47))
    (inputs : Need mode (fun p => InputAccess (UserSpan p.readable) m (r 1 + (r 0 <<< 3)) xs)) :
    RunToRet mode ⟨base + 106, r, f, m, fs⟩ (Returned initial fs m (scanSequences xs).2) := by
  induction xs generalizing r f with
  | nil =>
    have stop : (r 2).toInt ≤ (r 0).toInt := by simpa using hlen.le
    x86_block hm
    simp only [stop, decide_true, ite_true]
    x86_block hm
    refine ⟨sp.symm ▸ link, sp.symm ▸ caller, ?_, ?_, rfl, rfl, rfl, ?_⟩
    · exact congrArg (fun p => readLE m p 8) sp
    · exact congrArg (· + 8) sp
    · preserve_regs
  | cons x xs ih =>
    have live : (r 0).toInt < (r 2).toInt := by simp at hlen; omega
    x86_block hm
    simp only [not_le.mpr live, decide_false, Bool.false_eq_true, ite_false]
    x86_block hm
    obtain ⟨seqEq, tail⟩ := slots
    simp only [addZero, zeroAdd]
    simp only [InputAccess, Need.and] at inputs
    refine ⟨inputs.1, inputs.2.1, ?_⟩
    rw [seqEq, narrow, final_seq]
    by_cases final : x = 0xffffffff
    · rw [decide_eq_true final, ite_eq_left rfl, scanSequences, ite_eq_left final]
      x86_block hm 106
      apply ih
      · preserve_regs
      · exact sp
      · change 0 ≤ (r 0 + 1).toInt
        have := (rangeIndex_progress (r 0) (r 2) hi live).1
        omega
      · change (r 2).toInt = (r 0 + 1).toInt + _
        have := (rangeIndex_progress (r 0) (r 2) hi live).1
        simp at hlen
        omega
      · change Slots m (r 1 + ((r 0 + 1) <<< 3)) xs
        rw [stride, ← BitVec.add_assoc]
        exact tail
      · change Need mode (fun p => InputAccess _ m (r 1 + ((r 0 + 1) <<< 3)) xs)
        rw [stride, ← BitVec.add_assoc]
        exact inputs.2.2
    · rw [decide_eq_false final, ite_eq_right (by decide : false ≠ true), scanSequences,
        ite_eq_right final]
      x86_block hm
      refine ⟨sp.symm ▸ link, sp.symm ▸ caller, ?_, ?_, rfl, rfl, rfl, ?_⟩
      · exact congrArg (fun p => readLE m p 8) sp
      · exact congrArg (· + 8) sp
      · preserve_regs

private theorem compareCutoff (xs : List (BitVec 32)) (r initial : Nat → Word)
    (m : Memory) (fs : Word) (f : Flags) (hm : Mapped base btcdAMD64 m)
    (hk : CallerKept initial r) (sp : r 4 = initial 4)
    (hlen : (readLE m (r 2 + 16) 8).toInt = (xs.length : Int))
    (slots : Slots m (readLE m (r 2 + 8) 8) xs)
    (ex : Need mode (fun p => UserSpan p.executable base btcdAMD64.size))
    (link : Need mode (fun p => UserSpan p.readable (initial 4) 8))
    (caller : Need mode (fun _ => (readLE m (initial 4) 8).toNat < 2 ^ 47))
    (data : Need mode (fun p => UserSpan p.readable (r 2 + 8) 8))
    (count : Need mode (fun p => UserSpan p.readable (r 2 + 16) 8))
    (inputs : Need mode (fun p => InputAccess (UserSpan p.readable) m (readLE m (r 2 + 8) 8) xs)) :
    RunToRet mode ⟨base + 74, r, f, m, fs⟩ (Returned initial fs m
      (if (r 6).toInt < (r 1).toInt then true else (scanSequences xs).2)) := by
  x86_block hm
  by_cases passed : (r 6).toInt < (r 1).toInt
  · simp only [passed, decide_true, ite_true]
    x86_block hm
    exact ⟨sp.symm ▸ link, sp.symm ▸ caller,
      congrArg (fun p => readLE m p 8) sp, congrArg (· + 8) sp,
      rfl, rfl, rfl, by preserve_regs⟩
  · simp only [passed, decide_false, Bool.false_eq_true, ite_false]
    x86_block hm
    simp only [zeroAdd]
    refine ⟨data, count, ?_⟩
    apply loop xs
    · exact hm
    · preserve_regs
    · exact sp
    · change 0 ≤ (0 : Word).toInt
      decide
    · change (readLE m (r 2 + 16) 8).toInt = (0 : Word).toInt + _
      simpa only [Int.zero_add, show (0 : Word).toInt = 0 from rfl] using hlen
    · change Slots m (readLE m (r 2 + 8) 8 + 0) xs
      rw [addZero]
      exact slots
    · exact ex
    · exact link
    · exact caller
    · change Need mode (fun p => InputAccess _ m (readLE m (r 2 + 8) 8 + 0) xs)
      rw [addZero]
      exact inputs

private theorem epoch (xs : List (BitVec 32)) (r initial : Nat → Word)
    (m : Memory) (fs : Word) (f : Flags) (hm : Mapped base btcdAMD64 m)
    (hk : CallerKept initial r) (sp : r 4 = initial 4)
    (hlen : (readLE m (r 2 + 16) 8).toInt = (xs.length : Int))
    (slots : Slots m (readLE m (r 2 + 8) 8) xs)
    (ex : Need mode (fun p => UserSpan p.executable base btcdAMD64.size))
    (link : Need mode (fun p => UserSpan p.readable (initial 4) 8))
    (caller : Need mode (fun _ => (readLE m (initial 4) 8).toNat < 2 ^ 47))
    (data : Need mode (fun p => UserSpan p.readable (r 2 + 8) 8))
    (count : Need mode (fun p => UserSpan p.readable (r 2 + 16) 8))
    (inputs : Need mode (fun p => InputAccess (UserSpan p.readable) m (readLE m (r 2 + 8) 8) xs)) :
    RunToRet mode ⟨base + 60, r, f, m, fs⟩ (Returned initial fs m
      (if (r 6).toInt < ((-62135596800 : Word) + r 7).toInt then true
       else (scanSequences xs).2)) := by
  x86_block hm 74
  simp only [zeroAdd, addZero]
  exact compareCutoff xs _ _ _ _ _ hm (by preserve_regs) sp hlen slots ex link caller
    data count inputs

private theorem clockRep (v : Word) :
    v.getLsbD 63 = false ↔ v &&& 0x8000000000000000 = 0 := by
  change _ ↔ v &&& BitVec.twoPow 64 63 = 0
  rw [BitVec.and_twoPow]
  cases v.getLsbD 63 <;> decide

private theorem doubled (x : Word) : x + x = x <<< 1 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change x + x = x * (1 + 1)
  rw [BitVec.mul_add, show x * 1 = x from BitVec.mul_one x]

private theorem timeBlock (xs : List (BitVec 32)) (r initial : Nat → Word)
    (m : Memory) (fs : Word) (f : Flags) (hm : Mapped base btcdAMD64 m)
    (hk : CallerKept initial r) (sp : r 4 = initial 4)
    (hlen : (readLE m (r 2 + 16) 8).toInt = (xs.length : Int))
    (slots : Slots m (readLE m (r 2 + 8) 8) xs)
    (ex : Need mode (fun p => UserSpan p.executable base btcdAMD64.size))
    (link : Need mode (fun p => UserSpan p.readable (initial 4) 8))
    (caller : Need mode (fun _ => (readLE m (initial 4) 8).toNat < 2 ^ 47))
    (data : Need mode (fun p => UserSpan p.readable (r 2 + 8) 8))
    (count : Need mode (fun p => UserSpan p.readable (r 2 + 16) 8))
    (inputs : Need mode (fun p => InputAccess (UserSpan p.readable) m (readLE m (r 2 + 8) 8) xs)) :
    RunToRet mode ⟨base + 30, r, f, m, fs⟩ (Returned initial fs m
      (if (r 6).toInt < (unixSecondsOfWords (r 1) (r 7)).toInt then true
       else (scanSequences xs).2)) := by
  x86_block hm
  unfold unixSecondsOfWords
  by_cases old : (r 1).getLsbD 63 = false
  · rw [ite_eq_left ((clockRep _).mp old)]
    simp only [old, Bool.not_false, ite_true]
    exact epoch xs _ _ _ _ _ hm hk sp hlen slots ex link caller data count inputs
  · rw [ite_eq_right (mt (clockRep _).mpr old)]
    simp only [Bool.not_eq_true', old, Bool.true_eq_false, ite_false]
    x86_block hm 60
    simp only [zeroAdd, addZero, doubled (r 1)]
    exact epoch xs _ _ _ _ _ hm (by preserve_regs) sp hlen slots ex link caller data count inputs

private theorem returnSlot (sp : Word) : Apart (sp + 40) sp 8 := by
  have h := RiscV.DisjointRead.atOffsets sp (dst := 40) (src := 0)
    (width := 8) (count := 8) (by decide)
  rwa [addZero] at h

private theorem runFinality (base : Word) (r : Nat → Word) (m : Memory) (fs : Word) (f : Flags)
    (lock : BitVec 32) (xs : List (BitVec 32)) (mapped : Mapped base btcdAMD64 m)
    (apart : Apart (r 4 + 40) base btcdAMD64.size)
    (heap : Heap m (r 4 + 40) (r 0) lock xs)
    (ex : Need mode (fun p => UserSpan p.executable base btcdAMD64.size))
    (spill : Need mode (fun p => UserSpan p.writable (r 4 + 40) 8))
    (link : Need mode (fun p => UserSpan p.readable (r 4) 8))
    (caller : Need mode (fun _ => (readLE m (r 4) 8).toNat < 2 ^ 47))
    (access : Need mode (fun p => FinalityAccess (UserSpan p.readable) heap)) :
    RunToRet mode ⟨base, r, f, m, fs⟩ (Returned r fs (store64 m (r 4 + 40) (r 6))
      (finality lock ((r 3).truncate 32) (unixSecondsOfWords (r 1) (r 7)) xs)) := by
  simp only [FinalityAccess, Need.and] at access
  obtain ⟨wrap, lockRead, data, count, inputs⟩ := access
  have hm := mapped.afterStore 8 (r 6) apart
  have hk : CallerKept r r := fun _ _ _ _ _ _ _ _ => rfl
  have len := heap.lenField.after (r 6)
  have dataPtr := heap.dataField.after (r 6)
  have hcount := heap.length_eq
  have hslots := heap.inputs.after (r 6)
  have hnat : (lock.zeroExtend 64).toNat = lock.toNat :=
    BitVec.toNat_setWidth_of_le (by decide)
  have widen : BitVec.ofInt 64 (lock.toNat : Int) = lock.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, hnat]
    exact Nat.mod_eq_of_lt (by have := lock.isLt; omega)
  rw [← BitVec.add_zero base]
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨spill, ?_⟩
  x86_block hm
  simp only [zeroAdd, addZero]
  rw [heap.wrapper.after (r 6), heap.lockTime.after (r 6)]
  refine ⟨wrap, lockRead, ?_⟩
  simp only [narrow]
  have returnPC : Need mode (fun _ =>
      (readLE (store64 m (r 4 + 40) (r 6)) (r 4) 8).toNat < 2 ^ 47) := by
    rw [(returnSlot _).read_store _ _]
    exact caller
  unfold finality
  by_cases zero : lock = 0
  · subst lock
    rw [ite_eq_left rfl, ite_eq_left (by decide)]
    x86_block hm
    exact ⟨link, returnPC, rfl, rfl, rfl, rfl, rfl, by preserve_regs⟩
  · have nz : (lock.zeroExtend 64 == (0 : Word)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      have := congrArg BitVec.toNat eq
      rw [hnat] at this
      exact zero (BitVec.eq_of_toNat_eq this)
    rw [nz, ite_eq_right (by decide : false ≠ true), ite_eq_right zero, widen]
    x86_block hm
    simp only [narrow, hnat]
    change RunToRet mode ⟨(if (!decide (lock.toNat < 500000000)) then _ else _), _, _, _, _⟩ _
    by_cases low : (lock.toNat : Int) < 500000000
    · have lt : lock.toNat < 500000000 := by omega
      rw [ite_eq_left low, decide_eq_true lt, ite_eq_right (by decide)]
      x86_block hm
      apply compareCutoff xs
      · exact hm
      · preserve_regs
      · rfl
      · exact len ▸ hcount
      · exact dataPtr ▸ hslots
      · exact ex
      · exact link
      · exact returnPC
      · exact data
      · exact count
      · intro p hp
        exact dataPtr ▸ (inputs p hp).after heap.inputs (r 6)
    · have ge : ¬lock.toNat < 500000000 := by omega
      rw [ite_eq_right low, decide_eq_false ge, ite_eq_left (by decide)]
      apply timeBlock xs
      · exact hm
      · preserve_regs
      · rfl
      · exact len ▸ hcount
      · exact dataPtr ▸ hslots
      · exact ex
      · exact link
      · exact returnPC
      · exact data
      · exact count
      · intro p hp
        exact dataPtr ▸ (inputs p hp).after heap.inputs (r 6)

/-- For every represented call the pinned instructions terminate, return the
word-level absolute lock-time verdict and perform exactly the argument spill. -/
theorem executesFinality (base : Word) (r : Nat → Word) (m : Memory) (fs : Word) (f : Flags)
    (lock : BitVec 32) (xs : List (BitVec 32)) (mapped : Mapped base btcdAMD64 m)
    (apart : Apart (r 4 + 40) base btcdAMD64.size)
    (heap : Heap m (r 4 + 40) (r 0) lock xs) :
    Finishes ⟨base, r, f, m, fs⟩ (Returned r fs (store64 m (r 4 + 40) (r 6))
      (finality lock ((r 3).truncate 32) (unixSecondsOfWords (r 1) (r 7)) xs)) := by
  apply runFinality (mode := none) base r m fs f lock xs mapped apart heap <;>
    intro _ h <;> cases h

/-- The fork's x86-64 entry returns the Lean absolute lock-time verdict in RAX,
pops the original return address and writes only the eight-byte argument spill. -/
theorem returns_isLockTimeSatisfied (body : TxBody) (ctx : TxContext) (clock : LockTimeClock)
    (r : Nat → Word) (m : Memory) (fs : Word) (f : Flags)
    (mapped : Mapped btcdAMD64Entry btcdAMD64 m)
    (apart : Apart (r 4 + 40) btcdAMD64Entry btcdAMD64.size)
    (heap : Heap m (r 4 + 40) (r 0) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)))
    (heightRep : ((r 3).truncate 32).toInt = (ctx.height : Int))
    (timeRep : (unixSecondsOfWords (r 1) (r 7)).toInt = (ctx.timeFor clock : Int)) :
    Finishes ⟨btcdAMD64Entry, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ Returned r fs (store64 m (r 4 + 40) (r 6))
        (body.isLockTimeSatisfied clock ctx) t) := by
  rw [← finality_eq_isLockTimeSatisfied body ctx clock _ _ heightRep timeRep]
  obtain ⟨before, after, path, ret, last, ok⟩ :=
    executesFinality _ r m fs f _ _ mapped apart heap
  exact ⟨before, after, path, ret, last, ok.1.trans ((returnSlot _).read_store _ _), ok⟩

/-- The fork's x86-64 helper returns the Lean verdict with every access checked,
given executable code, a readable transaction and return slot, a canonical
caller address and a writable argument spill. -/
theorem checked_isLockTimeSatisfied (p : Permissions)
    (body : TxBody) (ctx : TxContext) (clock : LockTimeClock)
    (r : Nat → Word) (m : Memory) (fs : Word) (f : Flags)
    (mapped : Mapped btcdAMD64Entry btcdAMD64 m)
    (apart : Apart (r 4 + 40) btcdAMD64Entry btcdAMD64.size)
    (heap : Heap m (r 4 + 40) (r 0) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)))
    (ex : UserSpan p.executable btcdAMD64Entry btcdAMD64.size)
    (spill : UserSpan p.writable (r 4 + 40) 8)
    (link : UserSpan p.readable (r 4) 8)
    (caller : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (access : FinalityAccess (UserSpan p.readable) heap)
    (heightRep : ((r 3).truncate 32).toInt = (ctx.height : Int))
    (timeRep : (unixSecondsOfWords (r 1) (r 7)).toInt = (ctx.timeFor clock : Int)) :
    Returns p ⟨btcdAMD64Entry, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ Returned r fs (store64 m (r 4 + 40) (r 6))
        (body.isLockTimeSatisfied clock ctx) t) := by
  rw [← finality_eq_isLockTimeSatisfied body ctx clock _ _ heightRep timeRep]
  have checked := runFinality (mode := some p) _ r m fs f _ _ mapped apart heap
    (Need.some.mpr ex) (Need.some.mpr spill) (Need.some.mpr link)
    (Need.some.mpr caller) (Need.some.mpr access)
  rw [RunToRet] at checked
  obtain ⟨before, after, path, ret, last, ok⟩ := checked
  exact ⟨before, after, path, ret, last, ok.1.trans ((returnSlot _).read_store _ _), ok⟩

end BtcLean.Impl.ISA.X86
