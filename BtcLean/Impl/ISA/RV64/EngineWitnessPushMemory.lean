import BtcLean.Impl.ISA.RV64.EngineWitnessSetup
import BtcLean.Impl.ISA.Spend.PushExample

/-!
  # The RV64 fixture for two nonempty byte pushes

  The input index, transaction, guard and caller link are the same
  as in the OP_1 example. The locking script is five bytes long.
  Keep the pinned code and the supplied runtime data in place.

  Checked claims:
  * The machine sees the five selected locking bytes, an empty
    scriptSig and the first input of a three-input transaction.
  * The parser tables, type size and DropN message read back.
  * NewEngine and its allocation helpers have their original images.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Push

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The two slice dimensions equal the full encoded script length. -/
def regs : Nat → Word
  | 11 | 12 => word PushExample.bytes.length
  | i => EngineWitness.regs i

/-- Append the existing RV64 code and data to the common input. -/
def parts : List Segment := PushExample.parts ++ EngineWitness.parts.drop 18

/-- The five-byte script fits before the rest of the fixture. -/
theorem ordered : Segment.ordered 0 parts = true := by decide +kernel

/-- The constructor and Execute use this single memory image. -/
def memory : Memory := Segment.load parts

/-- Input zero has empty scriptSig and the represented transaction
has exactly three inputs. -/
def entry : Spend.Entry (DataAccess permissions.readable) memory old (regs 13) (regs 14)
    0 3 0 :=
  PushExample.entry ordered (fun _ align fit => ⟨align, readable (fit.trans (by decide))⟩)

/-- The locking slice reads back every encoded opcode and byte. -/
theorem script : ∀ i (hi : i < PushExample.bytes.length),
    memory (regs 10 + word i) = PushExample.bytes[i].toBitVec :=
  PushExample.script ordered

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

/-- A segment installed again at the same address retains the
original access permissions, liveness and separation. -/
theorem reload {a : Word} {bytes : Array (BitVec 8)} {access : Prop}
    (i : Nat) (idx : parts[i]? = some (.image a bytes))
    (prior : Loaded live old EngineWitness.memory a bytes access) :
    Loaded live old memory a bytes access :=
  ⟨Segment.mapped ordered idx, prior.2⟩

/-- NewEngine's linked callees, type descriptors and barrier flag
are present in the five-byte fixture. -/
theorem setup : Setup permissions live old memory := by
  have h := EngineWitness.setup
  exact ⟨reload 29 rfl h.engine, reload 21 rfl h.jump, reload 19 rfl h.allocator,
    reload 41 rfl h.engineType, reload 39 rfl h.pairType, h.flag, h.protectedFlag, h.separate,
    disabled, h.frame, h.read, h.write, h.aligned⟩

/-- The slice allocator and its element descriptor are available. -/
theorem stackSetup : StackSetup permissions live old memory := by
  have h := EngineWitness.stackSetup
  exact ⟨reload 23 rfl h.jump, reload 20 rfl h.allocator, reload 37 rfl h.element⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.Push
