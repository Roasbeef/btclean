import BtcLean.Impl.ISA.X86.EngineWitnessSetup
import BtcLean.Impl.ISA.Spend.ZeroNopExample

/-!
  # The AMD64 OP_0 OP_NOP fixture

  The shared three-input fixture retains its transaction fields,
  linked code and metadata. Replace the first script with OP_0
  OP_NOP and add the 44-byte false result message. Both messages
  and the type size word are explicit replay data.

  Checked claims:
  * The new byte ranges fit without overlap.
  * The selected index, scriptSig and transaction fields satisfy
    Spend.Entry. Both locking bytes are in memory.
  * The tokenizer tables, error size and both messages read back.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.ZeroNop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment dropText old separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.ISA.Spend.ZeroNopExample (falseText)

set_option maxRecDepth 16384

/-- The incoming Go arguments select input zero and no verification flags. -/
def regs : Nat → Word
  | 0 => 0x1000
  | 1 | 3 => 2
  | 4 => 0x8000
  | 5 => 0x7318
  | 7 => 0x2000
  | 14 => 0x6000
  | _ => 0

/-- Replace the byte at 0x1000 by two bytes. Insert the false
message immediately before the existing DropN message. -/
def parts : List Segment :=
  [.image 0x1000 #[0, 97]] ++ (EngineWitness.parts.drop 1).take 38 ++
  [.image 0xad607b falseText] ++ EngineWitness.parts.drop 39

/-- The list is nonoverlapping and fits into the address space. -/
theorem ordered : Segment.ordered 0 parts = true := by decide +kernel

/-- The entire constructor and Execute fixture share this memory. -/
def memory : Memory := Segment.load parts

/-- All 256 installed records give the original tokenizer fields. -/
theorem tables : LiveTables memory btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
  live_amd64 (Segment.readField (i := 45) ordered rfl)
    (Segment.records (i := 44) ordered rfl) (Segment.mapped (i := 43) ordered rfl)

/-- The pinned error interface table points at the fixture word
containing the size of a three-word Go error. -/
theorem errorSize :
    readLE memory (btcdAMD64ErrorITabBase + 8) 8 = errorType btcdAMD64ErrorITab ∧
    errorType btcdAMD64ErrorITab = 0xa42ec0 ∧
    readLE memory (errorType btcdAMD64ErrorITab) 8 = 24 := by
  have h : Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab memory :=
    Segment.mapped (i := 41) ordered rfl
  have value := readText (by decide +kernel) h 8 8 (by decide +kernel)
  exact ⟨value, by decide +kernel, Segment.readField (i := 37) ordered rfl⟩

/-- The entire replay message occupies the 46 bytes named by DropN. -/
theorem dropMessage : dropText.size = 46 ∧ Mapped 0xad7d6f dropText memory :=
  ⟨by decide +kernel, Segment.mapped (i := 40) ordered rfl⟩

/-- The entire 44-byte error message is present at the address
used by CheckErrorCondition. -/
theorem falseMessage : Mapped 0xad607b falseText memory :=
  Segment.mapped (i := 39) ordered rfl

/-- The caller supplied the two consecutive bytes OP_0 OP_NOP. -/
theorem script : Mapped (regs 0) #[0, 97] memory :=
  Segment.mapped (i := 0) ordered rfl

/-- The runtime guard lies below all constructor and execution frames. -/
theorem guard : readLE memory (regs 14 + 16) 8 = 0x7000 :=
  Segment.readField (i := 16) ordered rfl

/-- The write barrier word is zero at entry. -/
theorem disabled : readLE memory btcdAMD64Barrier 4 = 0 := by
  have zero : ∀ i : Nat, i < 8 → memory (btcdAMD64Barrier + BitVec.ofNat 64 i) =
      ((0 : Word) >>> (8 * i)).truncate 8 :=
    Segment.installed (seg := .field btcdAMD64Barrier 0) ordered
      (Segment.listed (i := 46) rfl)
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

end BtcLean.Impl.ISA.X86.EngineWitness.ZeroNop
