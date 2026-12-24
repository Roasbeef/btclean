import BtcLean.Impl.ISA.X86.VerifyResponder

/-!
  # Core x86-64 memory for the OP_1 example

  The two scripts fit inline in Core's prevector layout. Load the
  pinned symbols and initialized guards at bias zero. The caller
  supplies an empty witness by passing null and asks for a status
  word at 0x4000. The stack and canary match CoreSpendCheck.

  Checked claims:
  * The image segments are ordered and do not overlap or wrap.
  * Both script lengths, the OP_1 byte, TLS canary and incoming
    return link read back from the resulting memory.
-/

namespace BtcLean.Impl.ISA.X86.VerifyWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 16384

/-- The two script pointers, null witness, zero flags, checker, error
pointer and incoming RSP follow the SysV replay. -/
def regs : Nat → Word
  | 4 => 0x28008
  | 7 => 0x2000
  | 6 => 0x3000
  | 2 | 1 => 0
  | 8 => 0x4800
  | 9 => 0x4000
  | j => BitVec.ofNat 64 (0x29010 + j)

/-- Segments for the short scripts, caller data, stack and linked code.
The spare stack starts with the replay's nonzero fill byte. -/
def parts : List Segment :=
  [.field 0x201c 0,
   .image 0x3000 #[0x51],
   .field 0x301c 1,
   .field 0x4000 0xffffffff,
   .field 0x6028 0xc0ffee,
   ⟨0x27000, 4096, fun _ => 0x5a⟩,
   .field 0x28008 0x5000,
   .image coreAMD64StackCopyBase coreAMD64StackCopy,
   .image coreAMD64StackMoveBase coreAMD64StackMove,
   .image coreAMD64ScriptNumBase coreAMD64ScriptNum,
   .image coreAMD64EvalScriptBase coreAMD64EvalScript,
   .image coreAMD64VerifyScriptBase coreAMD64VerifyScript,
   .image coreAMD64IsPayToScriptHashBase coreAMD64IsPayToScriptHash,
   .image coreAMD64GetOpBase coreAMD64GetOp,
   .image coreAMD64IsWitnessProgramBase coreAMD64IsWitnessProgram,
   .image coreAMD64SizedDeleteBase coreAMD64SizedDelete,
   .image coreAMD64OperatorNewBase coreAMD64OperatorNew,
   .image coreAMD64EvalDispatchBase coreAMD64EvalDispatch,
   .field 0xd04a98 0x6028,
   .field coreAMD64WitnessGuard 1,
   .field coreAMD64TrueGuard 1,
   .field coreAMD64FalseGuard 1,
   .field coreAMD64OneGuard 1,
   .field coreAMD64ZeroGuard 1]

/-- Each entry fits between its predecessor and successor without wrap. -/
theorem ordered : Segment.ordered 0 parts = true := by decide +kernel

/-- All machine instructions and caller data share one address space. -/
def memory : Memory := Segment.load parts

/-- The first script has zero bytes and the second has one byte. -/
theorem lengths :
    readLE memory (regs 7 + 28) 4 = 0 ∧ readLE memory (regs 6 + 28) 4 = 1 := by
  have empty : ∀ i : Nat, i < 8 → memory (regs 7 + 28 + BitVec.ofNat 64 i) =
      ((0 : Word) >>> (8 * i)).truncate 8 :=
    Segment.installed (seg := .field (regs 7 + 28) 0) ordered (Segment.listed (i := 0) rfl)
  have one : ∀ i : Nat, i < 8 → memory (regs 6 + 28 + BitVec.ofNat 64 i) =
      ((1 : Word) >>> (8 * i)).truncate 8 :=
    Segment.installed (seg := .field (regs 6 + 28) 1) ordered (Segment.listed (i := 2) rfl)
  simp (disch := decide) only [readLE, empty, one]
  exact ⟨rfl, rfl⟩

/-- The single locking byte encodes OP_1. -/
theorem opcode : memory (regs 6) = (0x51 : UInt8).toBitVec := by
  have h : Mapped 0x3000 #[0x51] memory := Segment.mapped (i := 1) ordered rfl
  have b := h 0 (by decide)
  rw [BitVec.add_zero] at b
  exact b

/-- The thread's canary is the replay value. -/
theorem canary : readLE memory (0x6000 + 40) 8 = 0xc0ffee :=
  Segment.readField (i := 4) ordered rfl

/-- The incoming stack word holds the replay's return address. -/
theorem link : readLE memory (sp + 2632) 8 = 0x5000 :=
  Segment.readField (i := 6) ordered rfl

end BtcLean.Impl.ISA.X86.VerifyWitness
