import BtcLean.Impl.ISA.SignatureCacheImages
import BtcLean.Impl.ISA.X86.CheckSchnorrFrame
import BtcLean.Impl.ISA.X86.SchnorrHashFrame
import BtcLean.Impl.ISA.X86.XOnlyCtor
import BtcLean.Impl.ISA.X86.XOnlyVerifyBlocks

/-!
  # The code blocks of x86-64 CheckSchnorrSignature

  The function copies the key into a local object, reads the hash type,
  computes the signature hash and calls the method of the key. Each
  failure writes the number of its error.

  Checked claims:
  * Every call gets the arguments of the reference check.
  * A zero hash type in a signature of 65 bytes leads to the exit for the
    hash type error.
  * The virtual call takes the direct path when the table names the
    function of the class itself. Otherwise it calls the function that the
    table names.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs this sig err exec table tx data ver : Word}

/-- The live registers after the key object has its address in R14. -/
def keyed (g : Nat → Word) (sp : Word) : Nat → Word := fun j => if j = 14 then sp + 16 else g j

/-- The call of the key constructor in the branch for each length. -/
theorem keySite (long : Bool) (text : Text p m) (room : Room p sp) (top : r 4 = sp) :
    CheckedArrives p ⟨here + (if long then 160 else 368), r, f, m, fs⟩ (fun t =>
      Calling sp fs (keyed r sp) m XOnly.ctorBase (here + (if long then 181 else 389)) t ∧
      t.regs 7 = sp + 16#64 ∧ t.regs 6 = r 1 ∧ t.regs 2 = 32) := by
  obtain ⟨code, ex⟩ := text
  cases long
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    x86_walk code ex room [top]
    refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl,
      rfl⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, keyed]

/-- A byte test is nonzero exactly when the byte is. -/
private theorem tested {b : BitVec 8} (h : b ≠ 0) : ¬(BitVec.zeroExtend 64
    (BitVec.truncate 32 (BitVec.signExtend 64 b)) == 0#64) = true := by
  intro zero
  apply h
  have := congrArg (BitVec.truncate 8) (beq_iff_eq.mp zero)
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 b))) = b from ?_] at this
  · exact this
  · ext i lt
    simp [BitVec.getElem_signExtend, show i < 64 by omega, lt]

/-- The last byte of a long signature is its hash type. -/
theorem typeSite (text : Text p m) (sigAt : r 5 = sig) (kind : BitVec 8)
    (area : UserSpan p.readable (sig + 64#64) 1)
    (byte : readLE m (sig + 64#64) 1 = kind.zeroExtend 64) :
    CheckedArrives p ⟨here + 181, r, f, m, fs⟩ (fun t =>
      t.pc = here + (if kind = 0 then 344 else 195) ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      (t.regs 8).truncate 8 = kind) := by
  obtain ⟨code, ex⟩ := text
  x86_steps 1 code ex code [sigAt, area, byte, true_and]
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 kind) = kind by simp]
  by_cases none : kind = 0#8
  · subst none
    simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl,
      by simp [calleeSaved, put_apply], rfl⟩
  · rw [ite_eq_right (tested none), ite_eq_right none]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl,
      by simp [calleeSaved, put_apply], by simp [put_apply]⟩

/-- A signature of 64 bytes has the hash type zero. -/
theorem defaultSite (text : Text p m) :
    CheckedArrives p ⟨here + 389, r, f, m, fs⟩ (fun t => t.pc = here + 195 ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 4 = r 4 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      (t.regs 8).truncate 8 = 0#8) := by
  obtain ⟨code, ex⟩ := text
  x86_block code 195
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
    rfl⟩

/-- The hash buffer is cleared and the hash function called. Two arguments
are on the stack. -/
theorem hashSite (text : Text p m) (room : Room p sp) (top : r 4 = sp) (thisAt : r 3 = this)
    (checker : UserSpan p.readable this 40)
    (away : DisjointRead (sp - BitVec.ofNat 64 49384) 49560 this 40)
    (txAt : readLE m (this + 8#64) 8 = tx) (dataAt : readLE m (this + 32#64) 8 = data)
    (present : data ≠ 0) :
    CheckedArrives p ⟨here + 195, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling (sp - 16) fs r heap SchnorrHash.here (here + 255) t ∧
      Changes (spots sp [(18446744073709551600#64, 32), (48#64, 32)]) m heap ∧
      readLE heap (sp - 16) 8 = data ∧ readLE heap (sp + 8#64) 8 = sp + 48#64 ∧
      t.regs 7 = sp + 48#64 ∧ t.regs 6 = r 13 ∧ t.regs 2 = tx ∧
      (t.regs 1).truncate 32 = (readLE m (this + 20#64) 4).truncate 32 ∧
      (t.regs 8).truncate 8 = (r 8).truncate 8 ∧
      (t.regs 9).truncate 32 = (r 15).truncate 32) := by
  obtain ⟨code, ex⟩ := text
  have c8 : UserSpan p.readable (this + 8#64) 8 := checker.field 8 8 (by decide)
  have c16 : UserSpan p.readable (this + 16#64) 4 := checker.field 16 4 (by decide)
  have c20 : UserSpan p.readable (this + 20#64) 4 := checker.field 20 4 (by decide)
  have c32 : UserSpan p.readable (this + 32#64) 8 := checker.field 32 8 (by decide)
  have a8 : DisjointRead (sp - BitVec.ofNat 64 49384) 49560 (this + 8#64) 8 :=
    away.field 8 8 (by decide)
  have a20 : DisjointRead (sp - BitVec.ofNat 64 49384) 49560 (this + 20#64) 4 :=
    away.field 20 4 (by decide)
  x86_walk code ex room [top, thisAt, c8, c16, c20, c32, true_and, txAt, dataAt,
    StackReads.foreign a8, StackReads.foreign a20]
  have some : ¬(data == 0#64) = true := fun h => present (beq_iff_eq.mp h)
  rw [ite_eq_right some]
  x86_walk code ex room [top, thisAt, c8, c16, c20, c32, true_and, txAt, dataAt,
    StackReads.foreign a8, StackReads.foreign a20]
  have link : sp + 18446744073709551600#64 - 8 = sp + 18446744073709551592#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  refine ⟨by dsimp only; decide, _, .refl, _,
    ⟨?_, rfl, by rw [link], link.symm, ?_⟩, ?_, ?_, ?_, rfl, rfl, rfl,
    ?_, ?_, ?_⟩
  · dsimp only; decide
  · simp [calleeSaved, put_apply]
  · spot_changes
  · stack_reads
  · stack_reads
  · simp [put_apply]
  · simp [put_apply]
  · simp [put_apply]

/-- After a failed hash the function reports the hash type error. -/
theorem hashFailed (text : Text p m) (room : Room p sp) (top : r 4 = sp - 16)
    (bad : (r 0).truncate 8 = 0#8) :
    CheckedArrives p ⟨here + 255, r, f, m, fs⟩ (fun t => t.pc = here + 344 ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j = r j)) := by
  obtain ⟨code, ex⟩ := text
  x86_steps 1 code ex room [top]
  rw [bad]
  simp (config := { decide := true }) only [↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, by simp [calleeSaved, put_apply]⟩

/-- The method of the key gets the hash and the signature. -/
theorem verifySite (text : Text p m) (room : Room p sp) (top : r 4 = sp - 16)
    (good : (r 0).truncate 8 = 1#8) (thisAt : r 3 = this) (keyAt : r 14 = sp + 16#64)
    (hash : readLE m (sp + 8#64) 8 = sp + 48#64)
    (checker : UserSpan p.readable this 8) (first : readLE m this 8 = table)
    (entry : UserSpan p.readable (table + 56#64) 8)
    (method : readLE m (table + 56#64) 8 = coreAMD64VerifySchnorrSignatureBase) :
    CheckedArrives p ⟨here + 255, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m XOnly.verifyBase (here + 308) t ∧ t.regs 7 = sp + 16#64 ∧
      t.regs 6 = sp + 48#64 ∧ t.regs 2 = r 5 ∧ t.regs 1 = 64) := by
  obtain ⟨code, ex⟩ := text
  x86_steps 1 code ex room [top]
  rw [good]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_steps 1 code ex room [top, thisAt, first, checker, hash, entry, method, true_and]
  have same : (!coreAMD64VerifySchnorrSignatureBase == here + 18446744073709543376#64) = false := by
    decide
  rw [same]
  simp only [Bool.false_eq_true, ↓reduceIte]
  x86_walk code ex room [top, keyAt]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, rfl,
    rfl⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]

/-- A class with its own verifier is called through the virtual table. -/
theorem cachedSite (text : Text p m) (room : Room p sp) (top : r 4 = sp - 16)
    (good : (r 0).truncate 8 = 1#8) (thisAt : r 3 = this) (keyAt : r 14 = sp + 16#64)
    (hash : readLE m (sp + 8#64) 8 = sp + 48#64)
    (checker : UserSpan p.readable this 8) (first : readLE m this 8 = table)
    (entry : UserSpan p.readable (table + 56#64) 8)
    (method : readLE m (table + 56#64) 8 = coreAMD64CachingVerifySchnorrSignatureBase) :
    CheckedArrives p ⟨here + 255, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64CachingVerifySchnorrSignatureBase (here + 467) t ∧
      t.regs 7 = this ∧ t.regs 6 = r 5 ∧ t.regs 2 = 64 ∧ t.regs 1 = sp + 16#64 ∧
      t.regs 8 = sp + 48#64) := by
  obtain ⟨code, ex⟩ := text
  x86_steps 1 code ex room [top]
  rw [good]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_steps 1 code ex room [top, thisAt, first, checker, hash, entry, method, true_and]
  have other : (!coreAMD64CachingVerifySchnorrSignatureBase == here + 18446744073709543376#64) =
      true := by decide
  rw [other]
  simp only [↓reduceIte]
  x86_walk code ex room [top, keyAt, thisAt, hash, method, first]
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, rfl,
    rfl, rfl⟩
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]

/-- Its answer goes to the same place as the one of the method of the key. -/
theorem joinSite (text : Text p m) :
    CheckedArrives p ⟨here + 467, r, f, m, fs⟩ (fun t => t = ⟨here + 308, r, f, m, fs⟩) := by
  obtain ⟨code, ex⟩ := text
  x86_block code 308
  exact ⟨by dsimp only; decide, _, .refl, rfl⟩

/-- The number of the error at each failing site. -/
def reason (off : Word) : Word := if off = 101 then 44 else if off = 344 then 45 else 46

/-- The memory after an error is written to a place that may be null. -/
def failed (m : Memory) (err number : Word) : Memory :=
  if err = 0 then m else storeLE 4 m err number

/-- Clear the result and go to the epilogue. -/
local macro "returned " code:ident : tactic =>
  `(tactic|
    (x86_block $code 116
     exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl,
       by simp [calleeSaved, put_apply], rfl⟩))

/-- Every failure stores its number and returns false. -/
theorem errorSite {off : Word} (text : Text p m) (errAt : r 12 = err)
    (which : off = 101 ∨ off = 344 ∨ off = 308) (rejected : off = 308 → (r 0).truncate 8 = 0#8)
    (area : err ≠ 0 → UserSpan p.writable err 4) :
    CheckedArrives p ⟨here + off, r, f, m, fs⟩ (fun t => t.pc = here + 116 ∧ t.fsBase = fs ∧
      t.mem = failed m err (reason off) ∧ t.regs 4 = r 4 ∧
      (∀ j ∈ calleeSaved, t.regs j = r j) ∧ (t.regs 0).truncate 8 = 0#8) := by
  obtain ⟨code, ex⟩ := text
  by_cases null : err = 0
  · have at_ : r 12 = 0#64 := errAt.trans null
    simp only [failed, null, ↓reduceIte]
    rcases which with rfl | rfl | rfl
    · x86_steps 1 code ex code [at_]
      simp only [beq_self_eq_true, ↓reduceIte]
      returned code
    · x86_steps 1 code ex code [at_]
      simp only [beq_self_eq_true, ↓reduceIte]
      returned code
    · x86_steps 1 code ex code [rejected rfl]
      simp (config := { decide := true }) only [↓reduceIte]
      x86_steps 1 code ex code [at_]
      simp only [beq_self_eq_true, ↓reduceIte]
      returned code
  · have write := area null
    have some : ¬(err == 0#64) = true := fun h => null (beq_iff_eq.mp h)
    simp only [failed, null, ↓reduceIte]
    rcases which with rfl | rfl | rfl
    · x86_steps 1 code ex code [errAt]
      rw [ite_eq_right some]
      x86_steps 1 code ex code [errAt]
      returned code
    · x86_steps 1 code ex code [errAt]
      rw [ite_eq_right some]
      x86_steps 2 code ex code [errAt]
      returned code
    · x86_steps 1 code ex code [rejected rfl]
      simp (config := { decide := true }) only [↓reduceIte]
      x86_steps 1 code ex code [errAt]
      rw [ite_eq_right some]
      x86_steps 2 code ex code [errAt]
      returned code

/-- A good signature leads to the epilogue with the result true. -/
theorem goodSite (text : Text p m) (good : (r 0).truncate 8 = 1#8) :
    CheckedArrives p ⟨here + 308, r, f, m, fs⟩ (fun t => t.pc = here + 116 ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 4 = r 4 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      t.regs 0 = r 0) := by
  obtain ⟨code, ex⟩ := text
  x86_block code
  rw [good]
  simp (config := { decide := true }) only [↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩

end BtcLean.Impl.ISA.X86.CheckSchnorr
