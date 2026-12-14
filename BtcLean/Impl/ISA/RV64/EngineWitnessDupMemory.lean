import BtcLean.Impl.ISA.RV64.EngineWitnessSplit
import BtcLean.Impl.ISA.RV64.ExecuteDupSpend

/-!
  # RV64 caller memory with a linked OP_DUP helper

  The unlocking bytes and the selected input have the same
  addresses as in the two-push fixture. The linked DupN image
  occupies a separate interval between DropN and Next.

  Checked claims:
  * The segment list is ordered and contains the selected input.
  * The constructor, parser and DupN use their actual linked images.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.DupLayout

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- Keep every original symbol and insert DupN between DropN and Next. -/
def parts (i count : Nat) (sig pk : List UInt8) : List Segment :=
  SplitFixture.parts i count sig pk ((EngineWitness.parts.drop 18).take 18 ++
    .image btcdRV64DupNBase btcdRV64DupN :: EngineWitness.parts.drop 36)

/-- The represented caller supplies the two independent script byte vectors. -/
def memory (i count : Nat) (sig pk : List UInt8) : Memory :=
  Segment.load (parts i count sig pk)

variable {i count : Nat} {sig pk : List UInt8}

/-- Every permitted caller layout has disjoint segments in address order. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21) (small : sig.length ≤ 10000)
    (pkSmall : pk.length ≤ 10000) :
    Segment.ordered 0 (parts i count sig pk) = true :=
  SplitFixture.ordered valid fit small pkSmall (by decide +kernel)

variable (ok : Segment.ordered 0 (parts i count sig pk) = true)

/-- The caller's read permissions cover the selected transaction fields. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21) :
    Spend.Entry (DataAccess permissions.readable) (memory i count sig pk) old
      (Split.regs i pk 13) (Split.regs i pk 14) i count sig.length :=
  SplitFixture.entry valid fit ok (fun _ h size => ⟨h, readable (size.trans (by decide))⟩)

include ok

/-- A mapped symbol retains the permissions proved at its original address. -/
theorem reload {a : Word} {code : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count sig pk)[j]? = some (.image a code))
    (prior : Loaded live old EngineWitness.memory a code access) :
    Loaded live old (memory i count sig pk) a code access :=
  ⟨Segment.mapped ok idx, prior.2⟩

/-- The linked engine sees all allocation types and a disabled write barrier. -/
theorem setup : Setup permissions live old (memory i count sig pk) ∧
    StackSetup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.setup
  have s := EngineWitness.stackSetup
  refine ⟨⟨reload ok 21 rfl h.engine, reload ok 13 rfl h.jump, reload ok 11 rfl h.allocator,
    reload ok 34 rfl h.engineType, reload ok 32 rfl h.pairType, h.flag, h.protectedFlag,
    h.separate, ?_, h.frame, h.read, h.write, h.aligned⟩,
    reload ok 15 rfl s.jump, reload ok 12 rfl s.allocator, reload ok 30 rfl s.element⟩
  have zero : ∀ j : Nat, j < 8 →
      memory i count sig pk (btcdRV64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    Segment.installed (seg := .field btcdRV64Barrier 0) ok (Segment.listed (i := 40) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- The runtime guard leaves the linked DupN frame available. -/
theorem guard : readLE (memory i count sig pk) (Split.regs i pk 27 + 16) 8 = 0x7000 :=
  Segment.readField (i := 6) ok rfl

/-- Both parser methods use the original linked opcode and success tables. -/
theorem image : ParserImage permissions live (memory i count sig pk) old
    (Split.regs i pk 27) := by
  have h := EngineWitness.unlocking.image
  refine ⟨reload ok 23 rfl h.parser, reload ok 29 rfl h.next, h.guard, h.apart,
    by rw [guard ok]; decide, h.pointer, h.records, h.hits, ?_⟩
  exact live_rv64 (Segment.readField (i := 39) ok rfl)
    (Segment.records (i := 38) ok rfl) (Segment.mapped (i := 37) ok rfl)

/-- The actual DupN text is mapped, executable and disjoint from the caller. -/
theorem helper : Loaded live old (memory i count sig pk) btcdRV64DupNBase btcdRV64DupN
    (TextAccess permissions btcdRV64DupNBase btcdRV64DupN.size) := by
  have fit : btcdRV64DupNBase.toNat + btcdRV64DupN.size ≤ 0x400000 := by decide +kernel
  have lo : 0x10000 ≤ btcdRV64DupNBase.toNat := by decide
  refine ⟨Segment.mapped (i := 28) ok rfl, ⟨by decide, interval (by omega) ?_⟩,
    high (by decide) (by omega), separate (by decide) (by omega) (.inl (by decide))⟩
  intro x start last
  exact ⟨lo.trans start, last.trans_le fit⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.DupLayout

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The one-byte OP_DUP fixture uses the same addresses for every input. -/
def parts (i count : Nat) (sig : List UInt8) : List Segment :=
  DupLayout.parts i count sig [118]

/-- The represented caller supplies the one-byte locking program OP_DUP. -/
def memory (i count : Nat) (sig : List UInt8) : Memory :=
  Segment.load (parts i count sig)

variable {i count : Nat} {sig : List UInt8}

/-- Every permitted caller layout has disjoint segments in address order. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21) (small : sig.length ≤ 10000) :
    Segment.ordered 0 (parts i count sig) = true :=
  DupLayout.ordered valid fit small (by decide)

variable (ok : Segment.ordered 0 (parts i count sig) = true)

/-- The caller's read permissions cover the selected transaction fields. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21) :
    Spend.Entry (DataAccess permissions.readable) (memory i count sig) old
      (Split.regs i [118] 13) (Split.regs i [118] 14) i count sig.length :=
  DupLayout.entry ok valid fit

include ok

/-- A mapped symbol retains the permissions proved at its original address. -/
theorem reload {a : Word} {code : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count sig)[j]? = some (.image a code))
    (prior : Loaded live old EngineWitness.memory a code access) :
    Loaded live old (memory i count sig) a code access :=
  DupLayout.reload ok j idx prior

/-- The linked engine sees all allocation types and a disabled write barrier. -/
theorem setup : Setup permissions live old (memory i count sig) ∧
    StackSetup permissions live old (memory i count sig) :=
  DupLayout.setup ok

/-- The runtime guard leaves the linked DupN frame available. -/
theorem guard : readLE (memory i count sig) (Split.regs i [118] 27 + 16) 8 = 0x7000 :=
  DupLayout.guard ok

/-- Both parser methods use the original linked opcode and success tables. -/
theorem image : ParserImage permissions live (memory i count sig) old (Split.regs i [118] 27) :=
  DupLayout.image ok

/-- The actual DupN text is mapped, executable and disjoint from the caller. -/
theorem helper : Loaded live old (memory i count sig) btcdRV64DupNBase btcdRV64DupN
    (TextAccess permissions btcdRV64DupNBase btcdRV64DupN.size) :=
  DupLayout.helper ok

end BtcLean.Impl.ISA.RV64.EngineWitness.Dup
