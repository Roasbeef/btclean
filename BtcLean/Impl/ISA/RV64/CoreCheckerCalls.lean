import BtcLean.Impl.ISA.RV64.CoreCheckerKey
import BtcLean.Impl.ISA.RV64.CoreCheckerObject

/-!
  # The calls of the RV64 ECDSA checker

  Checked claims:
  * The digest function receives eight arguments in registers.
  * The checker calls the standard verifier directly.
  * The epilogue checks the guard and restores the caller's registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots StackReads.foreign StackReads.foreignTop Counts.same)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell back guard checker version table a stop : Word} {n : Nat}

private theorem positive {x : Word} (small : x.toNat < 2 ^ 63) :
    decide (x.toInt < (0#64 : Word).toInt) = false := by
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
  exact decide_eq_false (by rw [show (0#64 : Word).toInt = 0 from rfl]; omega)

/-- The last byte leaves the vector and the digest is requested. A
negative amount is refused under witness version zero only, and no amount
is negative. -/
theorem checkerType (linked : Linked p m) (room : Room p 61440 224 0 sp) (top : r 2 = sp)
    (block : r 9 = a) (end_ : r 23 = stop) (some : a ≠ stop)
    (read : Span p.readable (stop + 18446744073709551615#64) 1)
    (away : DisjointRead (sp - BitVec.ofNat 64 61440) (61440 + 224)
      (stop + 18446744073709551615#64) 1)
    (object : r 8 = checker) (access : Span p.readable checker 40) (even : checker.toNat % 8 = 0)
    (gap : DisjointRead (sp - BitVec.ofNat 64 61440) (61440 + 224) checker 40)
    (amount : (readLE m (checker + 24#64) 8).toNat < 2 ^ 63) (kind : r 18 = version) :
    CheckedArrives p ⟨checkRule + 260, r, m⟩ (fun t =>
      Calling sp (fun j => if j = 9 then sp + 8#64 else if j = 21 then sp + 32#64 else r j)
        (storeLE 8 (storeLE 8 m (sp + 16#64) stop) (sp + 16#64) (stop + 18446744073709551615#64))
        coreRV64SignatureHashBase (checkRule + 316) t ∧
      t.regs 10 = sp + 32#64 ∧ t.regs 11 = r 19 ∧ t.regs 12 = readLE m (checker + 8#64) 8 ∧
      t.regs 13 = ((readLE m (checker + 20#64) 4).truncate 32).signExtend 64 ∧
      t.regs 14 = readLE m (stop + 18446744073709551615#64) 1 ∧ t.regs 15 = checker + 24#64 ∧
      t.regs 16 = version ∧ t.regs 17 = readLE m (checker + 32#64) 8) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have a8 := field_access access even 8#64 8 (by decide) (by decide)
  have a20 := field_access access even 20#64 4 (by decide) (by decide)
  have a24 := field_access access even 24#64 8 (by decide) (by decide)
  have a32 := field_access access even 32#64 8 (by decide) (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g20 := gap.field 20 4 (by decide)
  have g24 := gap.field 24 8 (by decide)
  have g32 := gap.field 32 8 (by decide)
  have differ : (a == stop) = false := by simpa using some
  by_cases witness : version = 1#64
  · have test : (version != 1#64) = false := by simpa using witness
    rv_steps 4 linked ex room [top, block, end_, object, kind, differ, test, positive amount,
      StackReads.foreign away, StackReads.foreign g8, StackReads.foreign g20,
      StackReads.foreign g24, StackReads.foreign g32]
    refine ⟨⟨Nat.mod_one _, read⟩, ?_⟩
    rv_steps 2 linked ex room [top, block, end_, object, kind, differ, test, positive amount,
      StackReads.foreign away, StackReads.foreign g8, StackReads.foreign g20,
      StackReads.foreign g24, StackReads.foreign g32]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have test : (version != 1#64) = true := by simpa using witness
    rv_steps 4 linked ex room [top, block, end_, object, kind, differ, test, positive amount,
      StackReads.foreign away, StackReads.foreign g8, StackReads.foreign g20,
      StackReads.foreign g24, StackReads.foreign g32]
    refine ⟨⟨Nat.mod_one _, read⟩, ?_⟩
    rv_steps 1 linked ex room [top, block, end_, object, kind, differ, test, positive amount,
      StackReads.foreign away, StackReads.foreign g8, StackReads.foreign g20,
      StackReads.foreign g24, StackReads.foreign g32]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The digest returns. The standard verifier is called directly. -/
theorem checkerVerify (linked : Linked p m) (top : r 2 = sp) (object : r 8 = checker)
    (vec : r 9 = sp + 8#64) (digest : r 21 = sp + 32#64) (key : r 22 = sp + 64#64)
    (method : readLE m checker 8 = table) (read : DataAccess p.readable checker 8)
    (entry : readLE m (table + 48#64) 8 = coreRV64VerifyECDSASignatureBase)
    (read2 : DataAccess p.readable (table + 48#64) 8) :
    CheckedArrives p ⟨checkRule + 316, r, m⟩ (fun t =>
      Calling sp r m coreRV64PubKeyVerifyBase (checkRule + 342) t ∧
      t.regs 10 = sp + 64#64 ∧ t.regs 11 = sp + 32#64 ∧ t.regs 12 = sp + 8#64) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have same : (coreRV64VerifyECDSASignatureBase !=
      coreRV64CheckECDSASignatureBase + 18446744073709540042#64) = false := by decide
  rv_steps 2 linked ex linked [object, method, entry, vec, digest, key, same]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
    rfl⟩

/-- The verdict moves to a saved register and the copy is freed. -/
theorem checkerDrop (linked : Linked p m) (room : Room p 61440 224 0 sp) (top : r 2 = sp)
    (first : readLE m (sp + 8#64) 8 = a) (last : readLE m (sp + 24#64) 8 = a + word n)
    (some : a ≠ 0) :
    CheckedArrives p ⟨checkRule + 342, r, m⟩ (fun t =>
      Calling sp (fun j => if j = 9 then a else if j = 21 then word n else if j = 8 then r 10
        else r j) m (HeapService.delete).base (checkRule + 366) t ∧
      t.regs 10 = a ∧ t.regs 11 = word n) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have span : a + word n - a = word n := X86.Counts.span a n
  have test : (a == 0#64) = false := by simpa using some
  rv_steps 2 linked ex room [top, first, last, span, test]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl⟩

/-- Back to the epilogue. -/
theorem checkerBack (linked : Linked p m) :
    CheckedArrives p ⟨checkRule + 366, r, m⟩ (fun t => t.pc = checkRule + 108 ∧ t.mem = m ∧
      ∀ j ∈ 2 :: saved, t.regs j = r j) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  rv_steps 1 linked ex linked [] 108
  exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply]⟩

/-- An empty key gives the answer zero. -/
theorem checkerZero (linked : Linked p m) :
    CheckedArrives p ⟨checkRule + 106, r, m⟩ (fun t => t.pc = checkRule + 108 ∧ t.mem = m ∧
      t.regs 8 = 0 ∧ ∀ j ≠ 8, t.regs j = r j) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  rv_steps 1 linked ex linked [] 108
  exact ⟨_, .refl, rfl, rfl, rfl, fun j ne => by simp [put_apply, ne]⟩

/-- The epilogue checks the guard and restores the caller's registers. -/
theorem checkerLeave (linked : Linked p m) (room : Room p 61440 224 0 sp) (top : r 2 = sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 61440) (61440 + 224) cell guard)
    (hold : r 20 = cell) (saves : Slots m sp (checkSaved g guard back))
    (even : back.toNat % 2 = 0) (kept : ∀ j ∈ [3, 4, 24, 25, 26, 27], r j = g j) :
    CheckedArrives p ⟨checkRule + 108, r, m⟩ (fun t => CallSite (sp + 224#64) g back t ∧
      t.mem = m ∧ t.regs 10 = r 8) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have s2 := seen.read
  simp only [Slots, checkSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saves
  obtain ⟨s136, s152, s160, s168, s176, s184, s192, s200, s208, s216, -⟩ := saves
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at kept
  rv_steps 2 linked ex room [top, hold, seen.value, s136, s152, s160, s168, s176, s184, s192,
    s200, s208, s216, bne_self_eq_false]
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [saved, put_apply, kept]⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
