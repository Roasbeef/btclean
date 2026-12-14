import BtcLean.Impl.ISA.Spend.SplitFixture
import BtcLean.Impl.ISA.X86.EngineWitnessSequenceMemory

/-!
  # The indexed AMD64 btcd fixture for two scripts

  Put the two nonempty scripts above the caller stack and the selected input pointer
  after all of the linked images. The constructor sees the supplied
  input count and index. Its register and stack arguments continue to
  use the original entry convention.

  Checked claims:
  * Every selected input field and linked segment has its stated value.
  * The original constructor code, allocator descriptors, stack guard,
    barrier flag and all 256 initialized opcode records are available.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig pk : List UInt8} {first second : Script.Token}

/-- The index and locking bytes use the ordinary AMD64 register convention. -/
abbrev regs := Sequence.regs

/-- The scriptSig follows the locking script. Both precede the linked images. -/
def parts (i count : Nat) (sig pk : List UInt8) : List Segment :=
  SplitFixture.parts i count sig pk Sequence.images

/-- Both scripts fit between the caller frame and the installed text. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21)
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000) :
    Segment.ordered 0 (parts i count sig pk) = true :=
  SplitFixture.ordered valid fit sigSmall pkSmall (by decide +kernel)

/-- The constructor and interpreter share the same installed segments. -/
def memory (i count : Nat) (sig pk : List UInt8) : Memory :=
  Segment.load (parts i count sig pk)

/-- The selected input supplies the unlocking header with its actual length. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000) :
    Spend.Entry (UserSpan permissions.readable) (memory i count sig pk) old
      (regs i pk 7) (regs i pk 6) i count sig.length :=
  SplitFixture.entry valid fit (ordered valid fit sigSmall pkSmall)
    (fun _ _ hi => readable (hi.trans (by decide)))

/-- Installing an image in this memory preserves its original access,
liveness and separation from the constructor. -/
theorem reload (ok : Segment.ordered 0 (parts i count sig pk) = true)
    {a : Word} {text : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count sig pk)[j]? = some (.image a text))
    (prior : Loaded live old EngineWitness.memory a text access) :
    Loaded live old (memory i count sig pk) a text access :=
  ⟨Segment.mapped ok idx, prior.2⟩

private theorem disabled (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    readLE (memory i count sig pk) btcdAMD64Barrier 4 = 0 := by
  have zero : ∀ j : Nat, j < 8 → memory i count sig pk (btcdAMD64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    Segment.installed (seg := .field btcdAMD64Barrier 0) ok
      (Segment.listed (i := 37) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- Both object allocations and the constructor frame are available. -/
theorem setup (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Setup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.setup
  exact ⟨reload ok 18 rfl h.engine, reload ok 11 rfl h.allocator,
    reload ok 30 rfl h.engineType, reload ok 28 rfl h.pairType, h.flag,
    h.protectedFlag, h.separate, disabled ok, h.frame, h.read, h.write⟩

/-- The stack allocator and element descriptor are present. -/
theorem stackSetup (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    StackSetup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.stackSetup
  exact ⟨reload ok 12 rfl h.allocator, reload ok 26 rfl h.element⟩

/-- Both parser images, the guard and the complete opcode table are initialized. -/
theorem parser (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    ParserImage permissions live (memory i count sig pk) old (regs i pk 14) := by
  have h := EngineWitness.unlocking.image
  have guard : readLE (memory i count sig pk) (regs i pk 14 + 16) 8 = 0x7000 :=
    Segment.readField (i := 6) ok rfl
  exact ⟨reload ok 20 rfl h.parser, reload ok 25 rfl h.next, h.guard, h.apart,
    by rw [guard]; decide, h.pointer, h.records, h.hits,
    live_amd64 (Segment.readField (i := 36) ok rfl)
      (Segment.records (i := 35) ok rfl) (Segment.mapped (i := 34) ok rfl)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Split
