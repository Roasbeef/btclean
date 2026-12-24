import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperSave
import BtcLean.Impl.ISA.RV64.ForwardCopy
import BtcLean.Impl.ISA.Core.LegacyField

/-!
  # Script storage at RV64 EvalChecksig for any script code

  EvalChecksig copies the script code into a private CScript. A range of
  at most 28 bytes stays inside the object. A longer range asks malloc
  for storage and records its capacity and pointer first.

  Checked claims:
  * A nonempty range of at most 28 bytes enters the copy loop inline.
  * A longer range reaches the malloc stub with exactly its length.
  * The copy loop transfers every byte of the range to either destination.

  These intervals do not mention a locking script template. They take the
  source address and the length from the arguments of the helper.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)
open Scan (Framed)
open scoped ForwardCopy

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory} {array src dst bits : Word} {n : Nat}

/-- The private CScript holding the script code lies at this address. -/
def codeObject : Word := checkFrame + 56

/-- The version and the size word of the private CScript. -/
def CodeLengths (m : Memory) (size : Nat) : Prop :=
  readLE m (checkFrame + 20) 4 = 0 ∧ readLE m (checkFrame + 84) 4 = word size

/-- The copy loop walks from the source to the destination up to its end. -/
def CodeCursor (src dst : Word) (n : Nat) (r : Nat → Word) : Prop :=
  r 6 = dst ∧ r 12 = src ∧ r 14 = dst + word n

/-- A four-byte field returns the stored word when that word fits. -/
theorem read_storeWord (m : Memory) (a : Word) {k : Nat} (small : k < 2 ^ 32) :
    readLE (storeLE 4 m a (word k)) a 4 = word k := by
  have fits : ((word k).truncate 32).zeroExtend 64 = word k := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  refine Eq.trans (Core.Legacy.Field.read4 ?_) fits
  intro j hj
  have off : (a + word j - a).toNat = j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  simp only [storeLE, off, ite_eq_left hj]

set_option maxHeartbeats 3200000 in
-- Check the mixed-width initialization of the 32-byte prevector.
/-- A script code of at most 28 bytes stays inline. The helper records its
length and version and enters the byte loop without an allocation. -/
theorem startInlineCode
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (regs : CheckLive array r bits) (start : r 12 = src) (stop : r 13 = src + word n)
    (pos : 0 < n) (small : n ≤ 28) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 278, r, m⟩ (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 350 ∧ CheckLive array u.regs bits ∧
      u.regs 3 = r 3 ∧ u.regs 4 = r 4 ∧ CodeCursor src codeObject n u.regs ∧
      CodeLengths u.mem n ∧ Framed m u.mem checkFrame 120) := by
  have top := regs.1
  have ver := regs.2.1
  have len : src + word n - src = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have size : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have apart : src + word n ≠ src := by
    intro same
    rw [same, BitVec.sub_self] at len
    have := congrArg BitVec.toNat len
    simp [size] at this
    omega
  rv_window mapped ex
  rv_stores mapped ex as ready with [top, start, stop, ver]
  rw [len, Tokenizer.extend_small (by omega : n < 2 ^ 31), size]
  have limit : (28 : Word).toNat = 28 := rfl
  rw [limit, ite_eq_left (by simp; omega)]
  rv_window ready ex
  rv_window ready ex
  rv_stores ready ex as current with [top, start]
  rw [stop, start, ite_eq_right (by simpa using apart)]
  refine ⟨_, .refl, rfl, ?_, rfl, rfl, ⟨rfl, start, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simpa (config := { decide := true }) only [CheckLive, put_apply, ↓reduceIte] using regs
  · exact (BitVec.add_assoc checkFrame 56 (word n)).symm
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]
    exact read_storeWord _ _ (k := 0) (by decide)
  · exact read_storeWord _ _ (by omega)
  · iterate 7
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl

/-- After the allocation call is prepared, the source address waits in the
private frame while the length and the end pointer stay in saved registers. -/
def AtCodeMalloc (array bits src : Word) (n : Nat) (r : Nat → Word) (m : Memory)
    (u : State) : Prop :=
  u.pc = coreRV64MallocPLTBase ∧ u.regs 1 = coreRV64EvalCheckSigBase + 322 ∧
  u.regs 10 = word n ∧ u.regs 24 = word n ∧ u.regs 25 = word n ∧ u.regs 26 = 28 ∧
  u.regs 27 = src + word n ∧ CheckLive array u.regs bits ∧
  u.regs 3 = r 3 ∧ u.regs 4 = r 4 ∧ readLE u.mem (checkFrame + 8) 8 = src ∧
  readLE u.mem (checkFrame + 20) 4 = 0 ∧ Framed m u.mem checkFrame 120

set_option maxHeartbeats 3200000 in
-- Check the mixed-width initialization of the 32-byte prevector.
/-- A longer script code asks malloc for exactly its own length. -/
theorem startHeapCode
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (regs : CheckLive array r bits) (start : r 12 = src) (stop : r 13 = src + word n)
    (large : 28 < n) (bound : n < 2 ^ 31) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 278, r, m⟩
      (AtCodeMalloc array bits src n r m) := by
  have top := regs.1
  have ver := regs.2.1
  have len : src + word n - src = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have size : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have low : word n <<< 32 >>> 32 = word n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, size,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rv_window mapped ex
  rv_stores mapped ex as ready with [top, start, stop, ver]
  rw [len, Tokenizer.extend_small bound, size]
  have limit : (28 : Word).toNat = 28 := rfl
  rw [limit, ite_eq_right (by simp; omega)]
  rv_window ready ex
  rv_stores ready ex as current with [top, start]
  rw [low]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, stop, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simpa (config := { decide := true }) only [CheckLive, put_apply, ↓reduceIte] using regs
  · exact readLE_store64 _ _ _
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]
    exact read_storeWord _ _ (k := 0) (by decide)
  · iterate 7
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl

/-- The state in which malloc returns to the helper with a buffer. -/
def FromCodeMalloc (array bits src ptr : Word) (n : Nat) (m : Memory) (r : Nat → Word) : Prop :=
  r 10 = ptr ∧ r 24 = word n ∧ r 25 = word n ∧ r 26 = 28 ∧ r 27 = src + word n ∧
  CheckLive array r bits ∧ readLE m (checkFrame + 8) 8 = src ∧ readLE m (checkFrame + 20) 4 = 0

set_option maxHeartbeats 3200000 in
-- Check the pointer, capacity and tagged size of the external prevector.
/-- A non-null buffer becomes the external storage of the script code, and
the byte loop starts at the saved source address. -/
theorem acceptHeapCode {ptr : Word}
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (ready : FromCodeMalloc array bits src ptr n m r) (valid : ptr ≠ 0)
    (large : 28 < n) (bound : n < 2 ^ 31 - 29) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 322, r, m⟩ (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 350 ∧ CheckLive array u.regs bits ∧
      u.regs 3 = r 3 ∧ u.regs 4 = r 4 ∧ CodeCursor src ptr n u.regs ∧
      CodeLengths u.mem (n + 29) ∧ readLE u.mem codeObject 8 = ptr ∧
      Framed m u.mem checkFrame 120) := by
  obtain ⟨buf, len, wide, inline, stop, regs, saved, version⟩ := ready
  have top := regs.1
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [saved, ite_eq_right (by simpa [buf] using valid)]
  rv_window mapped ex
  rv_stores mapped ex as current with [top, wide, buf]
  have sum : word n + 29 = word (n + 29) := by
    simp only [word, BitVec.ofNat_add]
    rfl
  have size : (word (n + 29)).toNat = n + 29 := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have count : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have limit : (28 : Word).toNat = 28 := rfl
  rw [wide, sum, Tokenizer.extend_small (by omega), inline, size, limit,
    ite_eq_right (by simp)]
  rv_window current ex
  rv_stores current ex as final with [top, len]
  have apart : src + word n ≠ src := by
    intro same
    have := congrArg (fun x => (x - src).toNat) same
    simp only [BitVec.add_comm src, BitVec.add_sub_cancel, BitVec.sub_self, count] at this
    simp at this
    omega
  rw [stop, ite_eq_right (by simpa using apart)]
  refine ⟨_, .refl, rfl, ?_, rfl, rfl, ⟨rfl, rfl, congrArg (ptr + ·) len⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa (config := { decide := true }) only [CheckLive, put_apply, ↓reduceIte] using regs
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, version]
  · exact read_storeWord _ _ (by omega)
  · dsimp only [codeObject]
    simp (disch := decide) only [DisjointRead.read_field]
    exact readLE_store64 _ _ _
  · iterate 3
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl

/-- The linked loop copies every byte of the script code. It preserves the
helper's saved arguments and all reads outside the destination. -/
theorem copyCode
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (liveRegs : CheckLive array r bits) (cursor : CodeCursor src dst n r)
    (read : Span permissions.readable src n) (write : Span permissions.writable dst n)
    (apart : DisjointRead dst n src n) (pos : 0 < n) (bound : n < 2 ^ 31) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 350, r, m⟩ (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 366 ∧ CheckLive array u.regs bits ∧
      u.regs 3 = r 3 ∧ u.regs 4 = r 4 ∧ Core.Copy.Prefix m u.mem src dst n n) := by
  obtain ⟨t, trace, next, copied, _, _, regs⟩ := ForwardCopy.run
    (fromReg := 12) (toReg := 6) (tmp := 15) (limit := 14)
    (pc := coreRV64EvalCheckSigBase + 350) (done := coreRV64EvalCheckSigBase + 366)
    (src := src) (dst := dst) (n := n) (r := r) mapped ex read write apart pos bound
    cursor.2.1 cursor.1 cursor.2.2 (by decide) (by rv_copy_step ex)
  exact ⟨t, trace, next, by simpa (disch := decide) only [CheckLive, regs] using liveRegs,
    regs 3 (by decide), regs 4 (by decide), copied⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
