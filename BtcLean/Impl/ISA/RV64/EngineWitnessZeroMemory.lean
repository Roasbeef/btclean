import BtcLean.Impl.ISA.RV64.EngineWitnessSetup
import BtcLean.Impl.ISA.Spend.ZeroNopExample

/-!
  # The RV64 OP_0 OP_NOP fixture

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

namespace BtcLean.Impl.ISA.RV64.EngineWitness.ZeroNop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.ISA.Spend.ZeroNopExample (falseText)

set_option maxRecDepth 16384

/-- The incoming Go arguments select input zero and no verification flags. -/
def regs : Nat → Word
  | 1 => 0x5000
  | 2 => 0x8000
  | 10 => 0x1000
  | 11 | 12 => 2
  | 13 => 0x2000
  | 27 => 0x6000
  | _ => 0

/-- Replace the byte at 0x1000 by two bytes. Insert the false
message immediately before the existing DropN message. -/
def parts : List Segment :=
  [.image 0x1000 #[0, 97]] ++ (EngineWitness.parts.drop 1).take 41 ++
  [.image 0x5ae763 falseText] ++ EngineWitness.parts.drop 42

/-- The list is nonoverlapping and fits into the address space. -/
theorem ordered : Segment.ordered 0 parts = true := by decide +kernel

/-- The entire constructor and Execute fixture share this memory. -/
def memory : Memory := Segment.load parts

/-- All 256 installed records give the original tokenizer fields. -/
theorem tables : LiveTables memory btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
  live_rv64 (Segment.readField (i := 47) ordered rfl)
    (Segment.records (i := 46) ordered rfl) (Segment.mapped (i := 45) ordered rfl)

/-- The pinned error interface table points at the fixture word
containing the size of a three-word Go error. -/
theorem errorSize :
    readLE memory (btcdRV64ErrorITabBase + 8) 8 = errorType btcdRV64ErrorITab ∧
    errorType btcdRV64ErrorITab = 0x51b880 ∧
    readLE memory (errorType btcdRV64ErrorITab) 8 = 24 := by
  have h : Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab memory :=
    Segment.mapped (i := 44) ordered rfl
  have value := Text.readText (by decide +kernel) h 8 8 (by decide +kernel)
  exact ⟨value, by decide +kernel, Segment.readField (i := 40) ordered rfl⟩

/-- The entire replay message occupies the 46 bytes named by DropN. -/
theorem dropMessage : dropText.size = 46 ∧ Text.Mapped 0x5b0457 dropText memory :=
  ⟨by decide +kernel, Segment.mapped (i := 43) ordered rfl⟩

/-- The entire 44-byte error message is present at the address
used by CheckErrorCondition. -/
theorem falseMessage : Text.Mapped 0x5ae763 falseText memory :=
  Segment.mapped (i := 42) ordered rfl

/-- The caller supplied the two consecutive bytes OP_0 OP_NOP. -/
theorem script : Text.Mapped (regs 10) #[0, 97] memory :=
  Segment.mapped (i := 0) ordered rfl

/-- The runtime guard lies below all constructor and execution frames. -/
theorem guard : readLE memory (regs 27 + 16) 8 = 0x7000 :=
  Segment.readField (i := 16) ordered rfl

/-- The write barrier word is zero at entry. -/
theorem disabled : readLE memory btcdRV64Barrier 4 = 0 := by
  have zero : ∀ i : Nat, i < 8 → memory (btcdRV64Barrier + BitVec.ofNat 64 i) =
      ((0 : Word) >>> (8 * i)).truncate 8 :=
    Segment.installed (seg := .field btcdRV64Barrier 0) ordered
      (Segment.listed (i := 48) rfl)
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

end BtcLean.Impl.ISA.RV64.EngineWitness.ZeroNop
