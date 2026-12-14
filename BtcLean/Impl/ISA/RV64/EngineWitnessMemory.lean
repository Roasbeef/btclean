import BtcLean.Impl.ISA.RV64.EngineWitnessSegment

/-!
  # The three-input OP_1 fixture and its linked symbols

  The caller selects input zero, whose scriptSig is empty. Its
  locking script is one OP_1 byte. The two other inputs have nonempty
  scriptSigs. The transaction, stack, guard and script addresses
  agree with the RV64 replay. The pinned itab supplies the error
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

namespace BtcLean.Impl.ISA.RV64.EngineWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

/-- The incoming Go arguments select input zero and no verification flags. -/
def regs : Nat → Word
  | 1 => 0x5000
  | 2 => 0x8000
  | 10 => 0x1000
  | 11 | 12 => 1
  | 13 => 0x2000
  | 27 => 0x6000
  | _ => 0

/-- The replay's expected DropN message, supplied as fixture data. -/
def dropText : Array (BitVec 8) :=
  "attempt to drop fewer than one item from stack".toUTF8.data.map UInt8.toBitVec

/-- The caller fields, linked images and initialized data in address order. -/
def parts : List Segment :=
  [.image 0x1000 #[81],
   .field 0x2008 0x3000,
   .field 0x2010 3,
   .field 0x2018 3,
   .field 0x3000 0x4000,
   .field 0x3008 0x4100,
   .field 0x3010 0x4200,
   .field 0x4028 0,
   .field 0x4030 0,
   .field 0x4038 0,
   .field 0x4128 0x1100,
   .field 0x4130 1,
   .field 0x4138 1,
   .field 0x4228 0x1100,
   .field 0x4230 1,
   .field 0x4238 1,
   .field 0x6010 0x7000,
   .field 0x8000 0x5000,
   .image btcdRV64ConvTBase btcdRV64ConvT,
   .image btcdRV64NewObjectBase btcdRV64NewObject,
   .image btcdRV64MakeSliceBase btcdRV64MakeSlice,
   .image btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline,
   .image btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline,
   .image btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline,
   .image btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode,
   .image btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition,
   .image btcdRV64EngineStepBase btcdRV64EngineStep,
   .image btcdRV64ExecuteBase btcdRV64Execute,
   .image btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop,
   .image btcdRV64NewEngineBase btcdRV64NewEngine,
   .image btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode,
   .image btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses,
   .image btcdRV64PushIntBase btcdRV64PushInt,
   .image btcdRV64PopBoolBase btcdRV64PopBool,
   .image btcdRV64NipNBase btcdRV64NipN,
   .image btcdRV64DropNBase btcdRV64DropN,
   .image btcdRV64NextBase btcdRV64Next,
   .image btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType,
   .image btcdRV64ByteTypeBase btcdRV64ByteType,
   .image btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType,
   .field (errorType btcdRV64ErrorITab) 24,
   .image btcdRV64EngineTypeBase btcdRV64EngineType,
   .image 0x5b0457 dropText,
   .image btcdRV64ErrorITabBase btcdRV64ErrorITab,
   .image btcdRV64SuccessBase btcdRV64Success,
   .table btcdRV64OpcodesBase btcdRV64Opcodes,
   .field btcdRV64Slot btcdRV64OpcodesBase,
   .field btcdRV64Barrier 0]

/-- The list is nonoverlapping and fits into the address space. -/
theorem ordered : Segment.ordered 0 parts = true := by decide +kernel

/-- The entire constructor and Execute fixture share this memory. -/
def memory : Memory := Segment.load parts

/-- All 256 installed records give the original tokenizer fields. -/
theorem tables : LiveTables memory btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
  live_rv64 (Segment.readField (i := 46) ordered rfl)
    (Segment.records (i := 45) ordered rfl) (Segment.mapped (i := 44) ordered rfl)

/-- The pinned error interface table points at the fixture word
containing the size of a three-word Go error. -/
theorem errorSize :
    readLE memory (btcdRV64ErrorITabBase + 8) 8 = errorType btcdRV64ErrorITab ∧
    errorType btcdRV64ErrorITab = 0x51b880 ∧
    readLE memory (errorType btcdRV64ErrorITab) 8 = 24 := by
  have h : Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab memory :=
    Segment.mapped (i := 43) ordered rfl
  have value := Text.readText (by decide +kernel) h 8 8 (by decide +kernel)
  exact ⟨value, by decide +kernel, Segment.readField (i := 40) ordered rfl⟩

/-- The entire replay message occupies the 46 bytes named by DropN. -/
theorem dropMessage : dropText.size = 46 ∧ Text.Mapped 0x5b0457 dropText memory :=
  ⟨by decide +kernel, Segment.mapped (i := 42) ordered rfl⟩

/-- The caller supplied one OP_1 byte. -/
theorem script : memory (regs 10) = (81 : UInt8).toBitVec := by
  have h : Text.Mapped 0x1000 #[81] memory := Segment.mapped (i := 0) ordered rfl
  have byte := h 0 (by decide)
  rw [BitVec.add_zero] at byte
  exact byte

/-- The runtime guard lies below all constructor and execution frames. -/
theorem guard : readLE memory (regs 27 + 16) 8 = 0x7000 :=
  Segment.readField (i := 16) ordered rfl

/-- The write barrier word is zero at entry. -/
theorem disabled : readLE memory btcdRV64Barrier 4 = 0 := by
  have zero : ∀ i : Nat, i < 8 → memory (btcdRV64Barrier + BitVec.ofNat 64 i) =
      ((0 : Word) >>> (8 * i)).truncate 8 :=
    Segment.installed (seg := .field btcdRV64Barrier 0) ordered
      (Segment.listed (i := 47) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

private theorem field {i : Nat} {a v : Word} (idx : parts[i]? = some (.field a v))
    (aligned : a.toNat % 8 = 0) (low : a.toNat + 8 ≤ old.toNat) :
    Spend.Field (DataAccess permissions.readable) memory old a v := by
  have upper : a.toNat + 8 ≤ 0x4070000 := low.trans (by decide)
  exact ⟨⟨aligned, readable upper⟩, separate (by decide) (by omega) (.inr low),
    Segment.readField ordered idx⟩

/-- The selected input is the first of three. The argument slice
contains a nil scriptSig pointer, length zero and capacity zero. -/
def entry : Spend.Entry (DataAccess permissions.readable) memory old (regs 13) (regs 14)
    0 3 0 where
  slots := 0x3000
  input := 0x4000
  script := 0
  cap := 0
  valid := by decide
  fits := by decide
  index := rfl
  size := field (i := 2) rfl (by decide) (by decide)
  data := field (i := 1) rfl (by decide) (by decide)
  slot := field (i := 4) rfl (by decide) (by decide)
  ptr := field (i := 7) rfl (by decide) (by decide)
  length := field (i := 8) rfl (by decide) (by decide)
  capacity := field (i := 9) rfl (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness
