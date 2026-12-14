import BtcLean.Impl.ISA.Spend.SequenceFixture
import BtcLean.Impl.ISA.RV64.EngineWitnessSetup

/-!
  # The RV64 linked caller for a variable locking script

  The input pointer array follows the pinned symbols. In the
  low caller frame only the slice fields and selected input are
  needed by the constructor. The locking bytes start above the
  stack and fit before the executable mapping.

  Checked claims:
  * The initial memory represents the selected input and script.
  * The pinned tokenizer tables, guard, barrier and allocation
    images are installed for every permitted script length.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The Go registers supply the locking slice and the selected input index. -/
def regs (i : Nat) (bytes : List UInt8) : Nat → Word
  | 10 => 0x9000
  | 11 | 12 => word bytes.length
  | 14 => word i
  | j => EngineWitness.regs j

/-- Reuse the original linked RV64 text, initialized data and opcode records. -/
def parts (i count : Nat) (bytes : List UInt8) : List Segment :=
  SequenceFixture.parts i count bytes (EngineWitness.parts.drop 18)

/-- The memory includes the caller fields, supplied locking script and linked images. -/
def memory (i count : Nat) (bytes : List UInt8) : Memory :=
  Segment.load (parts i count bytes)

variable {i count : Nat} {bytes : List UInt8}

/-- The common caller fields and the selected slot are disjoint from
the installed RV64 images and tables. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21) (small : bytes.length ≤ 10000) :
    Segment.ordered 0 (parts i count bytes) = true :=
  SequenceFixture.ordered valid fit small (by decide +kernel)

variable (ok : Segment.ordered 0 (parts i count bytes) = true)

/-- All represented constructor fields are readable through the selected index. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21) :
    Spend.Entry (DataAccess permissions.readable) (memory i count bytes) old
      (regs i bytes 13) (regs i bytes 14) i count 0 :=
  SequenceFixture.entry valid fit ok (fun _ h size => ⟨h, readable (size.trans (by decide))⟩)

include ok

/-- The locking slice in the register argument points to the original bytes. -/
theorem script : ∀ j (hj : j < bytes.length),
    memory i count bytes (regs i bytes 10 + word j) = bytes[j].toBitVec :=
  SequenceFixture.script ok

/-- The 256 pinned records and lookup bases are unchanged. -/
theorem tables : LiveTables (memory i count bytes) btcdRV64Slot btcdRV64OpcodesBase
    btcdRV64SuccessBase :=
  live_rv64 (Segment.readField (i := 37) ok rfl)
    (Segment.records (i := 36) ok rfl) (Segment.mapped (i := 35) ok rfl)

/-- The runtime guard is below the constructor and execution frames. -/
theorem guard : readLE (memory i count bytes) (regs i bytes 27 + 16) 8 = 0x7000 :=
  Segment.readField (i := 6) ok rfl

/-- The write barrier starts disabled. -/
theorem disabled : readLE (memory i count bytes) btcdRV64Barrier 4 = 0 := by
  have zero : ∀ j : Nat, j < 8 → memory i count bytes (btcdRV64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    Segment.installed (seg := .field btcdRV64Barrier 0) ok
      (Segment.listed (i := 38) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- A linked image at its original address retains its access and separation proofs. -/
theorem reload {a : Word} {code : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count bytes)[j]? = some (.image a code))
    (prior : Loaded live old EngineWitness.memory a code access) :
    Loaded live old (memory i count bytes) a code access :=
  ⟨Segment.mapped ok idx, prior.2⟩

/-- The RV64 caller loads the engine constructor, allocator and type descriptors. -/
theorem setup : Setup permissions live old (memory i count bytes) := by
  have h := EngineWitness.setup
  exact ⟨reload ok 20 rfl h.engine, reload ok 12 rfl h.jump, reload ok 10 rfl h.allocator,
    reload ok 32 rfl h.engineType, reload ok 30 rfl h.pairType, h.flag, h.protectedFlag,
    h.separate, disabled ok, h.frame, h.read, h.write, h.aligned⟩

/-- The linked slice allocator and its element type are mapped in the same memory. -/
theorem stackSetup : StackSetup permissions live old (memory i count bytes) := by
  have h := EngineWitness.stackSetup
  exact ⟨reload ok 14 rfl h.jump, reload ok 11 rfl h.allocator, reload ok 28 rfl h.element⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.Sequence
