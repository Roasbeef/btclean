import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.CheckSigCheckerCopy

/-!
  # The calls and the exit of the x86-64 ECDSA checker

  The checker passes its fields to the digest function and the results to
  the public key verifier. Then it frees the signature copy and returns
  the verdict.

  Checked claims:
  * The digest function receives the script, the transaction, the input
    index, the hash type, the amount and the signature version.
  * The verifier receives the key copy, the digest and the shorter
    signature.
  * The verdict byte survives the release of the copy.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs checker table a back guard : Word} {n : Nat}

/-- The digest function receives nine arguments. -/
theorem askDigest (linked : Linked p m) (room : StackRoom p 61440 224 0 sp) (top : r 4 = sp)
    (bp : r 5 = sp + 208#64) (object : r 3 = checker) (read : UserSpan p.readable checker 40) :
    CheckedArrives p ⟨checkRule + 349, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling (sp - 16#64) fs (put (put r 12 (sp + 48#64)) 13 (sp + 16#64)) heap
        coreAMD64SignatureHashBase (checkRule + 393) t ∧
      Changes (spots sp [(18446744073709551600#64, 16)]) m heap ∧
      readLE heap (sp + 18446744073709551600#64) 8 = r 13 ∧
      readLE heap (sp + 18446744073709551608#64) 8 = readLE m (checker + 32#64) 8 ∧
      t.regs 7 = sp + 48#64 ∧ t.regs 6 = r 14 ∧ t.regs 2 = readLE m (checker + 8#64) 8 ∧
      t.regs 1 = readLE m (checker + 20#64) 4 ∧ t.regs 8 = r 8 ∧ t.regs 9 = checker + 24#64) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have r8 : UserSpan p.readable (checker + 8#64) 8 := read.field 8 8 (by decide)
  have r20 : UserSpan p.readable (checker + 20#64) 4 := read.field 20 4 (by decide)
  have r32 : UserSpan p.readable (checker + 32#64) 8 := read.field 32 8 (by decide)
  x86_walk linked ex room [top, bp, object, r32, true_and]
  have low : sp + 18446744073709551600#64 - 8 = sp + 18446744073709551592#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨rfl, rfl, by rw [low], by rw [low]; rfl, ?_⟩, ?_, ?_,
    ?_, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · simp [calleeSaved, put_apply]
  · spot_changes
  · x86_norm [word]
  · x86_norm [word]
  · exact readLE_half m _

/-- The digest returns. The standard verifier is called directly. -/
theorem askVerify (linked : Linked p m) (room : StackRoom p 61440 224 0 sp)
    (top : r 4 = sp - 16#64) (object : r 3 = checker) (digest : r 12 = sp + 48#64)
    (vec : r 13 = sp + 16#64) (key : r 15 = sp + 80#64)
    (method : readLE m checker 8 = table) (read : UserSpan p.readable checker 8)
    (entry : readLE m (table + 48#64) 8 = coreAMD64VerifyECDSASignatureBase)
    (read2 : UserSpan p.readable (table + 48#64) 8) :
    CheckedArrives p ⟨checkRule + 393, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64PubKeyVerifyBase (checkRule + 432) t ∧
      t.regs 7 = sp + 80#64 ∧ t.regs 6 = sp + 48#64 ∧ t.regs 2 = sp + 16#64) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have top : r 4 = sp + 18446744073709551600#64 := top.trans (by rw [BitVec.sub_eq_add_neg]; rfl)
  x86_walk linked ex room [top, object, digest, vec, key, method, entry]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_walk linked ex room [top, object, digest, vec, key]
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [linkSlot_eq]; rfl
  all_goals simp [calleeSaved, put_apply, *]

/-- The verdict is spilled and the copy is freed. -/
theorem dropCopy (linked : Linked p m) (room : StackRoom p 61440 224 0 sp) (top : r 4 = sp)
    (bp : r 5 = sp + 208#64) (first : readLE m (sp + 16#64) 8 = a)
    (stop : readLE m (sp + 32#64) 8 = a + word n) (some : a ≠ 0) :
    CheckedArrives p ⟨checkRule + 432, r, f, m, fs⟩ (fun t => ∃ heap q,
      Calling sp fs q heap (HeapService.delete).base (checkRule + 519) t ∧ q 5 = sp + 208#64 ∧
      Changes (spots sp [(7, 9)]) m heap ∧ t.regs 7 = a ∧ t.regs 6 = word n ∧
      t.mem (sp + 7#64) = (r 0).truncate 8) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have count : a + (word n + -a) = word n := by
    rw [BitVec.add_comm (word n), ← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]
  x86_walk linked ex room [top, bp, first, stop, count] 501
  have differ : (a == 0#64) = false := by simpa using some
  simp only [differ, Bool.not_false, ↓reduceIte]
  x86_walk linked ex room [top, bp]
  refine ⟨by dsimp only; decide, _, .refl, _, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_,
    fun _ _ => rfl⟩, ?_, ?_, rfl, rfl, ?_⟩
  · dsimp only [HeapService.base]; decide
  · rw [linkSlot_eq]; rfl
  · simp [put_apply, bp]
  · spot_changes
  · simp [storeLE]

/-- The verdict is loaded again. -/
theorem reloadVerdict (linked : Linked p m) (room : StackRoom p 61440 224 0 sp) (top : r 4 = sp)
    (bp : r 5 = sp + 208#64) :
    CheckedArrives p ⟨checkRule + 519, r, f, m, fs⟩ (fun t => t.pc = checkRule + 461 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 208#64 ∧
      (t.regs 0).truncate 8 = m (sp + 7#64)) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  x86_steps 1 linked ex room [top, bp] 461
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, by simp [put_apply, top],
    by simp [put_apply, bp], by simp [put_apply, readByte]⟩

/-- The epilogue checks the guard and restores the caller's registers. -/
theorem checkerLeave (linked : Linked p m) (room : StackRoom p 61440 224 0 sp)
    (bp : r 5 = sp + 208#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (saved : Slots m sp (checkSaved g guard back))
    (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨checkRule + 461, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 224#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 0 = r 0) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  simp only [Slots, checkSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨s152, s168, s176, s184, s192, s200, s208, s216, -⟩ := saved
  x86_steps 1 linked ex room [bp, s152, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [bp, BitVec.add_assoc, BitVec.reduceNeg, BitVec.ofNat_eq_ofNat,
    BitVec.reduceAdd, BitVec.zero_add, s168, s176, s184, s192, s200, s208, s216, calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.CheckSig
