import BtcLean.Impl.ISA.X86.EngineWitnessSequenceWitMemory

/-!
  # x86-64 witness helper and constructor images

  Both new symbols lie in the original user text range. The loader
  retains the original converter, allocator, descriptors and parser.

  Checked claims:
  * Constructor and stack setup images are available.
  * The guard and width tables still satisfy the parser.
  * The two additional helpers are mapped and executable.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.SequenceWit

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan window)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count n : Nat} {bytes : List UInt8} {tokens : List Script.Token}

/-- Installing an image in this memory preserves its original access,
liveness and separation from the constructor. -/
theorem reload (ok : Segment.ordered 0 (parts i count n bytes) = true)
    {a : Word} {text : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count n bytes)[j]? = some (.image a text))
    (prior : Loaded live old EngineWitness.memory a text access) :
    Loaded live old (memory i count n bytes) a text access :=
  ⟨Segment.mapped ok idx, prior.2⟩

private theorem disabled (ok : Segment.ordered 0 (parts i count n bytes) = true) :
    readLE (memory i count n bytes) btcdAMD64Barrier 4 = 0 := by
  have zero : ∀ j : Nat, j < 8 → memory i count n bytes (btcdAMD64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    Segment.installed (seg := .field btcdAMD64Barrier 0) ok
      (Segment.listed (i := 39) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- Both object allocations and the constructor frame are available. -/
theorem setup (ok : Segment.ordered 0 (parts i count n bytes) = true) :
    Setup permissions live old (memory i count n bytes) := by
  have h := EngineWitness.setup
  exact ⟨reload ok 19 rfl h.engine, reload ok 11 rfl h.allocator,
    reload ok 32 rfl h.engineType, reload ok 30 rfl h.pairType, h.flag,
    h.protectedFlag, h.separate, disabled ok, h.frame, h.read, h.write⟩

/-- The stack allocator and element descriptor are present. -/
theorem stackSetup (ok : Segment.ordered 0 (parts i count n bytes) = true) :
    StackSetup permissions live old (memory i count n bytes) := by
  have h := EngineWitness.stackSetup
  exact ⟨reload ok 12 rfl h.allocator, reload ok 28 rfl h.element⟩

/-- Both parser images, the guard and the complete opcode table are initialized. -/
theorem parser (ok : Segment.ordered 0 (parts i count n bytes) = true) :
    ParserImage permissions live (memory i count n bytes) old (regs i bytes 14) := by
  have h := EngineWitness.unlocking.image
  have guard : readLE (memory i count n bytes) (regs i bytes 14 + 16) 8 = 0x7000 :=
    Segment.readField (i := 7) ok rfl
  exact ⟨reload ok 22 rfl h.parser, reload ok 27 rfl h.next, h.guard, h.apart,
    by rw [guard]; decide, h.pointer, h.records, h.hits,
    live_amd64 (Segment.readField (i := 38) ok rfl)
      (Segment.records (i := 37) ok rfl) (Segment.mapped (i := 36) ok rfl)⟩


/-- Both additional helper images are executable in the user text range. -/
theorem helper (ok : Segment.ordered 0 (parts i count n bytes) = true)
    {a : Word} {code : Array (BitVec 8)} (j : Nat)
    (idx : (parts i count n bytes)[j]? = some (.image a code))
    (bounds : 0x400000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x800000) :
    Loaded live old (memory i count n bytes) a code
      (UserSpan permissions.executable a code.size) := by
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) bounds.1
  refine ⟨Segment.mapped ok idx, RV64.EngineWitness.interval (by omega) ?_,
    high (by omega) (by omega), separate (by decide) (by omega) (.inl after)⟩
  intro x lo hi
  exact ⟨by omega, bounds.1.trans lo, hi.trans_le bounds.2⟩

/-- The two witness helpers use the original linked conversion path and error table. -/
theorem witness (ok : Segment.ordered 0 (parts i count n bytes) = true) :
    WitnessImage permissions live (memory i count n bytes) old :=
  ⟨helper ok 18 rfl (by decide +kernel), helper ok 21 rfl (by decide +kernel),
    reload ok 10 rfl (text 18 rfl (by decide +kernel)),
    reload ok 34 rfl (descriptor 40 rfl (by decide +kernel))⟩

end BtcLean.Impl.ISA.X86.EngineWitness.SequenceWit
