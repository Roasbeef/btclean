import BtcLean.Impl.ISA.Spend.SequenceFixture
import BtcLean.Impl.ISA.X86.EngineWitnessSetup

/-!
  # The indexed AMD64 btcd script fixture

  Put the script above the caller stack and the selected input pointer
  after all of the linked images. The constructor sees the supplied
  input count and index. Its register and stack arguments continue to
  use the original entry convention.

  Checked claims:
  * Every selected input field and linked segment has its stated value.
  * The original constructor code, allocator descriptors, stack guard,
    barrier flag and all 256 initialized opcode records are available.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {bytes : List UInt8} {tokens : List Script.Token}

/-- The constructor receives the selected index and locking slice
with the original flags, goroutine, transaction and stack pointer. -/
def regs (i : Nat) (bytes : List UInt8) : Nat → Word
  | 0 => 0x9000
  | 1 | 3 => word bytes.length
  | 6 => word i
  | j => EngineWitness.regs j

/-- The original AMD64 code and runtime data follow the common fixture. -/
def images : List Segment := EngineWitness.parts.drop 18

/-- The script sits below the code. The selected input pointer sits above it. -/
def parts (i count : Nat) (bytes : List UInt8) : List Segment :=
  SequenceFixture.parts i count bytes images

/-- All installed segments are ordered and nonoverlapping. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21) (small : bytes.length ≤ 10000) :
    Segment.ordered 0 (parts i count bytes) = true :=
  SequenceFixture.ordered valid fit small (by decide +kernel)

/-- NewEngine and Execute share the same caller memory. -/
def memory (i count : Nat) (bytes : List UInt8) : Memory :=
  Segment.load (parts i count bytes)

/-- The selected input has a nil unlocking slice and the stated index and count. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21) (small : bytes.length ≤ 10000) :
    Spend.Entry (UserSpan permissions.readable) (memory i count bytes) old
      (regs i bytes 7) (regs i bytes 6) i count 0 :=
  SequenceFixture.entry valid fit (ordered valid fit small)
    (fun _ _ hi => readable (hi.trans (by decide)))

/-- Installing an image in this memory preserves its original access,
liveness and separation from the constructor. -/
theorem reload (ok : Segment.ordered 0 (parts i count bytes) = true)
    {a : Word} {text : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count bytes)[j]? = some (.image a text))
    (prior : Loaded live old EngineWitness.memory a text access) :
    Loaded live old (memory i count bytes) a text access :=
  ⟨Segment.mapped ok idx, prior.2⟩

private theorem disabled (ok : Segment.ordered 0 (parts i count bytes) = true) :
    readLE (memory i count bytes) btcdAMD64Barrier 4 = 0 := by
  have zero : ∀ j : Nat, j < 8 → memory i count bytes (btcdAMD64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    Segment.installed (seg := .field btcdAMD64Barrier 0) ok
      (Segment.listed (i := 36) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- Both object allocations and the constructor frame are available. -/
theorem setup (ok : Segment.ordered 0 (parts i count bytes) = true) :
    Setup permissions live old (memory i count bytes) := by
  have h := EngineWitness.setup
  exact ⟨reload ok 17 rfl h.engine, reload ok 10 rfl h.allocator,
    reload ok 29 rfl h.engineType, reload ok 27 rfl h.pairType, h.flag,
    h.protectedFlag, h.separate, disabled ok, h.frame, h.read, h.write⟩

/-- The stack allocator and element descriptor are present. -/
theorem stackSetup (ok : Segment.ordered 0 (parts i count bytes) = true) :
    StackSetup permissions live old (memory i count bytes) := by
  have h := EngineWitness.stackSetup
  exact ⟨reload ok 11 rfl h.allocator, reload ok 25 rfl h.element⟩

/-- Both parser images, the guard and the complete opcode table are initialized. -/
theorem parser (ok : Segment.ordered 0 (parts i count bytes) = true) :
    ParserImage permissions live (memory i count bytes) old (regs i bytes 14) := by
  have h := EngineWitness.unlocking.image
  have guard : readLE (memory i count bytes) (regs i bytes 14 + 16) 8 = 0x7000 :=
    Segment.readField (i := 6) ok rfl
  exact ⟨reload ok 19 rfl h.parser, reload ok 24 rfl h.next, h.guard, h.apart,
    by rw [guard]; decide, h.pointer, h.records, h.hits,
    live_amd64 (Segment.readField (i := 35) ok rfl)
      (Segment.records (i := 34) ok rfl) (Segment.mapped (i := 33) ok rfl)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Sequence
