import BtcLean.Impl.ISA.X86.EngineResponderPositive
import BtcLean.Impl.ISA.RV64.EngineWitnessMemory

/-!
  # The three-input OP_1 fixture and its linked symbols

  The caller selects input zero, whose scriptSig is empty. Its
  locking script is one OP_1 byte. The two other inputs have nonempty
  scriptSigs. The transaction, stack, guard and script addresses
  agree with the AMD64 replay. The pinned itab supplies the error
  type pointer. The descriptor size and DropN message are explicit
  replay fixture data, outside the generated image list.

  Checked claims:
  * The sorted segments fit without overlap or address wrap.
  * The opcode table pointer, records and success flags agree with
    the checked tokenizer. The write barrier is disabled.
  * Reading the error type size and DropN string yields 24 and
    the 46-byte message checked by EngineCheck.
  * The selected transaction and input fields satisfy Spend.Entry.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment dropText old separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

/-- The incoming Go arguments select input zero and no verification flags. -/
def regs : Nat → Word
  | 0 => 0x1000
  | 1 | 3 => 1
  | 4 => 0x8000
  | 5 => 0x7318
  | 7 => 0x2000
  | 14 => 0x6000
  | _ => 0

/-- The first 18 segments are the shared replay inputs up to the
stack link. The remaining images are specific to AMD64. -/
def parts : List Segment :=
  RV64.EngineWitness.parts.take 18 ++
  [.image btcdAMD64ConvTBase btcdAMD64ConvT,
   .image btcdAMD64NewObjectBase btcdAMD64NewObject,
   .image btcdAMD64MakeSliceBase btcdAMD64MakeSlice,
   .image btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode,
   .image btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition,
   .image btcdAMD64EngineStepBase btcdAMD64EngineStep,
   .image btcdAMD64ExecuteBase btcdAMD64Execute,
   .image btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop,
   .image btcdAMD64NewEngineBase btcdAMD64NewEngine,
   .image btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode,
   .image btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses,
   .image btcdAMD64PushIntBase btcdAMD64PushInt,
   .image btcdAMD64PopBoolBase btcdAMD64PopBool,
   .image btcdAMD64NipNBase btcdAMD64NipN,
   .image btcdAMD64DropNBase btcdAMD64DropN,
   .image btcdAMD64NextBase btcdAMD64Next,
   .image btcdAMD64ByteSliceTypeBase btcdAMD64ByteSliceType,
   .image btcdAMD64ByteTypeBase btcdAMD64ByteType,
   .image btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType,
   .field (errorType btcdAMD64ErrorITab) 24,
   .image btcdAMD64EngineTypeBase btcdAMD64EngineType,
   .image 0xad7d6f dropText,
   .image btcdAMD64ErrorITabBase btcdAMD64ErrorITab,
   .image btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets,
   .image btcdAMD64SuccessBase btcdAMD64Success,
   .table btcdAMD64OpcodesBase btcdAMD64Opcodes,
   .field btcdAMD64Slot btcdAMD64OpcodesBase,
   .field btcdAMD64Barrier 0]

/-- The list is nonoverlapping and fits into the address space. -/
theorem ordered : Segment.ordered 0 parts = true := by decide +kernel

/-- The entire constructor and Execute fixture share this memory. -/
def memory : Memory := Segment.load parts

/-- All 256 installed records give the original tokenizer fields. -/
theorem tables : LiveTables memory btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
  live_amd64 (Segment.readField (i := 44) ordered rfl)
    (Segment.records (i := 43) ordered rfl) (Segment.mapped (i := 42) ordered rfl)

/-- The pinned error interface table points at the fixture word
containing the size of a three-word Go error. -/
theorem errorSize :
    readLE memory (btcdAMD64ErrorITabBase + 8) 8 = errorType btcdAMD64ErrorITab ∧
    errorType btcdAMD64ErrorITab = 0xa42ec0 ∧
    readLE memory (errorType btcdAMD64ErrorITab) 8 = 24 := by
  have h : Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab memory :=
    Segment.mapped (i := 40) ordered rfl
  have value := readText (by decide +kernel) h 8 8 (by decide +kernel)
  exact ⟨value, by decide +kernel, Segment.readField (i := 37) ordered rfl⟩

/-- The entire replay message occupies the 46 bytes named by DropN. -/
theorem dropMessage : dropText.size = 46 ∧ Mapped 0xad7d6f dropText memory :=
  ⟨by decide +kernel, Segment.mapped (i := 39) ordered rfl⟩

/-- The caller supplied one OP_1 byte. -/
theorem script : memory (regs 0) = (81 : UInt8).toBitVec := by
  have h : Mapped 0x1000 #[81] memory := Segment.mapped (i := 0) ordered rfl
  have byte := h 0 (by decide)
  rw [BitVec.add_zero] at byte
  exact byte

/-- The runtime guard lies below all constructor and execution frames. -/
theorem guard : readLE memory (regs 14 + 16) 8 = 0x7000 :=
  Segment.readField (i := 16) ordered rfl

/-- The write barrier word is zero at entry. -/
theorem disabled : readLE memory btcdAMD64Barrier 4 = 0 := by
  have zero : ∀ i : Nat, i < 8 → memory (btcdAMD64Barrier + BitVec.ofNat 64 i) =
      ((0 : Word) >>> (8 * i)).truncate 8 :=
    Segment.installed (seg := .field btcdAMD64Barrier 0) ordered
      (Segment.listed (i := 45) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

private theorem field {i : Nat} {a v : Word} (idx : parts[i]? = some (.field a v))
    (low : a.toNat + 8 ≤ old.toNat) :
    Spend.Field (UserSpan permissions.readable) memory old a v := by
  have upper : a.toNat + 8 ≤ 0x4070000 := low.trans (by decide)
  exact ⟨readable upper, separate (by decide) (by omega) (.inr low),
    Segment.readField ordered idx⟩

/-- The selected input is the first of three. The argument slice
contains a nil scriptSig pointer, length zero and capacity zero. -/
def entry : Spend.Entry (UserSpan permissions.readable) memory old (regs 7) (regs 6)
    0 3 0 where
  slots := 0x3000
  input := 0x4000
  script := 0
  cap := 0
  valid := by decide
  fits := by decide
  index := rfl
  size := field (i := 2) rfl (by decide)
  data := field (i := 1) rfl (by decide)
  slot := field (i := 4) rfl (by decide)
  ptr := field (i := 7) rfl (by decide)
  length := field (i := 8) rfl (by decide)
  capacity := field (i := 9) rfl (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness
