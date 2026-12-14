import BtcLean.Impl.ISA.RV64.VerifyResponder

/-!
  # Core RV64 caller memory for the inline scripts

  Install the linked images and caller data in CoreSpendCheck's
  address order. The verifier gets two inline prevectors, a null
  witness, clear flags and a nonnull status pointer. The initialized
  guards, resolved memset slot and canary are caller fixture data.

  Checked claims:
  * All segments fit in memory without overlap.
  * The verifier and resolved fill stub are executable. Both stack
    frames are available and the static empty witness is initialized.
  * The guard cell, canary and status word have their fixture values.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness (interval separate)
open BtcLean.Impl.ISA.RV64.Verify
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 16384

/-- The caller passes two inline scripts, no witness, a checker
address and a nonnull error pointer. -/
def regs : Nat → Word
  | 1 => 0x5000
  | 2 => 0x8000
  | 10 => 0x2000
  | 11 => 0x3000
  | 12 | 13 => 0
  | 14 => 0x4800
  | 15 => 0x4000
  | j => BitVec.ofNat 64 (0x9010 + j)

/-- Install the two length fields, OP_1, sentinel status, canary,
nonzero stack bytes, linked symbols, resolved words and static guards. -/
def parts : List Segment :=
  [.field 0x201c 0,
   .image 0x3000 #[81],
   .field 0x301c 1,
   .field 0x4000 0xffffffff,
   .field 0x6028 0xc0ffee,
   ⟨0x7000, 4096, fun _ => 0x5a⟩,
   .field 0x8008 0x5000,
   .image coreRV64MemsetPLTBase coreRV64MemsetPLT,
   .image coreRV64StackCopyBase coreRV64StackCopy,
   .image coreRV64StackMoveBase coreRV64StackMove,
   .image coreRV64ScriptNumBase coreRV64ScriptNum,
   .image coreRV64EvalScriptBase coreRV64EvalScript,
   .image coreRV64VerifyScriptBase coreRV64VerifyScript,
   .image coreRV64IsPayToScriptHashBase coreRV64IsPayToScriptHash,
   .image coreRV64GetOpBase coreRV64GetOp,
   .image coreRV64IsWitnessProgramBase coreRV64IsWitnessProgram,
   .image coreRV64SizedDeleteBase coreRV64SizedDelete,
   .image coreRV64GuardAcquireBase coreRV64GuardAcquire,
   .image coreRV64OperatorNewBase coreRV64OperatorNew,
   .image coreRV64InverseThreeBase coreRV64InverseThree,
   .image coreRV64VectorOverflowBase coreRV64VectorOverflow,
   .image coreRV64VectorMaxBase coreRV64VectorMax,
   .image coreRV64EvalDispatchBase coreRV64EvalDispatch,
   .field coreRV64MemsetSlot fill,
   .field 0xd04a98 0x6028,
   .image coreRV64ZeroGuard #[1],
   .image coreRV64OneGuard #[1],
   .image coreRV64FalseGuard #[1],
   .image coreRV64TrueGuard #[1],
   .image coreRV64WitnessGuard #[1]]

/-- The segments are sorted and nonoverlapping, with no address wrap. -/
theorem ordered : Segment.ordered 0 parts = true := by decide +kernel

/-- All checked calls use this initial memory. -/
def memory : Memory := Segment.load parts

variable {a b : Word} {n k : Nat} {code : Array (BitVec 8)}

/-- Two nonintersecting ranges in the fixture give disjoint machine reads. -/
theorem away (ok : a.toNat + n ≤ 2 ^ 64 ∧ b.toNat + k ≤ 2 ^ 64 ∧
    (a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat)) : DisjointRead a n b k :=
  separate ok.1 ok.2.1 ok.2.2

/-- All spans below the heap or above it are protected across runtime calls. -/
theorem kept (ok : a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ 0x5500 ∨ 0x6000 ≤ a.toNat)) :
    Span live a n := by
  apply interval ok.1
  intro x lo hi
  unfold live
  omega

/-- The preceding writes miss ranges outside the stack and status word. -/
theorem outside (ok : a.toNat + n ≤ 2 ^ 64 ∧
    (a.toNat + n ≤ 0x7000 ∨ 0x8000 ≤ a.toNat) ∧
    (a.toNat + n ≤ 0x4000 ∨ 0x4004 ≤ a.toNat)) : Outside sp (regs 15) a n := by
  have s : sp.toNat = 0x7d30 := by decide
  have t : (child sp).toNat = 0x7660 := by decide
  have e : (regs 15).toNat = 0x4000 := by decide
  exact ⟨away (by omega), away (by omega), fun _ => away (by omega)⟩

/-- Aligned data reads below the fixture bound are permitted. -/
theorem access (ok : a.toNat % n = 0 ∧ a.toNat + n ≤ 0xe00000) :
    DataAccess permissions.readable a n :=
  ⟨ok.1, readable ok.2⟩

/-- Halfword-aligned instructions in the linked text region may execute. -/
theorem executable (ok : a.toNat % 2 = 0 ∧ 0x60000 ≤ a.toNat ∧ a.toNat + n ≤ 0x900000) :
    TextAccess permissions a n :=
  ⟨ok.1, interval (by omega) fun _ lo hi => ⟨ok.2.1.trans lo, hi.trans_le ok.2.2⟩⟩

/-- Each listed text image in the code interval is executable, protected
and disjoint from the verifier's writes. -/
theorem text (i : Nat) (idx : parts[i]? = some (.image a code))
    (ok : a.toNat % 2 = 0 ∧ 0x60000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x900000) :
    LoadedText permissions live memory sp (regs 15) a code :=
  ⟨Segment.mapped ordered idx, executable ok, outside (by omega), kept (by omega)⟩

/-- The verifier has a mapped stub and a resolved target at the stated slot. -/
theorem loaded : Loaded permissions memory 0 sp (regs 15) fill := by
  obtain ⟨verify, ex, safe, _⟩ := text (a := coreRV64VerifyScriptBase)
    (code := coreRV64VerifyScript) 12 rfl (by decide +kernel)
  obtain ⟨stub, exec, apart, _⟩ := text (a := coreRV64MemsetPLTBase)
    (code := coreRV64MemsetPLT) 7 rfl (by decide +kernel)
  exact ⟨verify, ex, safe, stub, exec, apart, access (by decide),
    Segment.readField (i := 23) ordered rfl, outside (by decide), by decide⟩

/-- The aligned verifier and interpreter frames lie inside the supplied stack. -/
theorem frames : Frames permissions sp :=
  ⟨readable (by decide), writable (by decide) (by decide), by decide,
    readable (by decide), writable (by decide) (by decide)⟩

/-- Every listed guard byte is one. -/
theorem initialized (i : Nat) (idx : parts[i]? = some (.image a #[1])) :
    readLE memory a 1 ≠ 0 := by
  have first := Segment.mapped ordered idx 0 (by decide)
  rw [BitVec.add_zero] at first
  rw [readByte, show memory a = 1 from first]
  decide

/-- The static empty witness has already been initialized. -/
theorem ready : WitnessReady permissions memory 0 sp :=
  ⟨access (by decide), initialized 29 rfl, away (by decide)⟩

/-- The linked cell points to the caller's canary. -/
theorem cell : readLE memory (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028 :=
  Segment.readField (i := 24) ordered rfl

/-- Every helper sees the same initial canary. -/
theorem canary : readLE memory 0x6028 8 = 0xc0ffee := Segment.readField (i := 4) ordered rfl

/-- The status pointer initially points at a nonzero sentinel. -/
theorem sentinel : readLE memory (regs 15) 4 = 0xffffffff := by decide +kernel

end BtcLean.Impl.ISA.RV64.VerifyWitness
