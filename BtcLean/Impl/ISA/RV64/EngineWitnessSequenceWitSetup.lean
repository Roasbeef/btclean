import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceWitMemory

/-!
  # RV64 witness helper and constructor images

  Install the two linked helpers alongside the original converter
  and allocator. All executable permissions and data protections
  use the same ranges as the ordinary sequence entry.

  Checked claims:
  * The pinned opcode tables and runtime fields are mapped.
  * Constructor, stack setup and both witness helpers are available.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.SequenceWit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count n : Nat} {bytes : List UInt8} {tokens : List Script.Token}

variable (ok : Segment.ordered 0 (parts i count n bytes) = true)

include ok

/-- The 256 pinned records and lookup bases are unchanged. -/
theorem tables : LiveTables (memory i count n bytes) btcdRV64Slot btcdRV64OpcodesBase
    btcdRV64SuccessBase :=
  live_rv64 (Segment.readField (i := 40) ok rfl)
    (Segment.records (i := 39) ok rfl) (Segment.mapped (i := 38) ok rfl)

/-- The runtime guard is below the constructor and execution frames. -/
theorem guard : readLE (memory i count n bytes) (regs i bytes 27 + 16) 8 = 0x7000 :=
  Segment.readField (i := 7) ok rfl

/-- The write barrier starts disabled. -/
theorem disabled : readLE (memory i count n bytes) btcdRV64Barrier 4 = 0 := by
  have zero : ∀ j : Nat, j < 8 → memory i count n bytes (btcdRV64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    Segment.installed (seg := .field btcdRV64Barrier 0) ok
      (Segment.listed (i := 41) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- A linked image at its original address retains its access and separation proofs. -/
theorem reload {a : Word} {code : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count n bytes)[j]? = some (.image a code))
    (prior : Loaded live old EngineWitness.memory a code access) :
    Loaded live old (memory i count n bytes) a code access :=
  ⟨Segment.mapped ok idx, prior.2⟩

/-- The RV64 caller loads the engine constructor, allocator and type descriptors. -/
theorem setup : Setup permissions live old (memory i count n bytes) := by
  have h := EngineWitness.setup
  exact ⟨reload ok 22 rfl h.engine, reload ok 13 rfl h.jump, reload ok 11 rfl h.allocator,
    reload ok 35 rfl h.engineType, reload ok 33 rfl h.pairType, h.flag, h.protectedFlag,
    h.separate, disabled ok, h.frame, h.read, h.write, h.aligned⟩

/-- The linked slice allocator and its element type are mapped in the same memory. -/
theorem stackSetup : StackSetup permissions live old (memory i count n bytes) := by
  have h := EngineWitness.stackSetup
  exact ⟨reload ok 15 rfl h.jump, reload ok 12 rfl h.allocator, reload ok 31 rfl h.element⟩


/-- A mapped executable image in the caller's text range has the
required alignment, protection and separation from the constructor. -/
theorem helper {a : Word} {code : Array (BitVec 8)} (j : Nat)
    (idx : (parts i count n bytes)[j]? = some (.image a code))
    (okCode : a.toNat % 2 = 0 ∧ 0x10000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x400000) :
    Loaded live old (memory i count n bytes) a code (TextAccess permissions a code.size) := by
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) okCode.2.1
  refine ⟨Segment.mapped ok idx, ⟨okCode.1, interval (by omega) ?_⟩,
    high (by omega) (by omega), separate (by decide) (by omega) (.inl after)⟩
  intro x lo hi
  exact ⟨okCode.2.1.trans lo, hi.trans_le okCode.2.2⟩

/-- The two witness helpers use the original linked conversion path and error table. -/
theorem witness : BuildWitness.Image permissions live (memory i count n bytes) old :=
  ⟨helper ok 21 rfl (by decide +kernel), helper ok 24 rfl (by decide +kernel),
    reload ok 14 rfl (text 22 rfl (by decide +kernel)),
    reload ok 10 rfl (text 18 rfl (by decide +kernel)),
    reload ok 37 rfl (descriptor 43 rfl (by decide +kernel))⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.SequenceWit
