import BtcLean.Impl.ISA.RV64.EngineWitnessKeyHashDispatch

/-!
  # RV64 caller with the linked OP_HASH160 handler

  The extended image inserts opcodeHash160 between NewEngine
  and dispatchOpcode. All other symbols keep their addresses.

  Checked claims:
  * The segment list is ordered and contains the selected input.
  * The handler is executable and separate from the constructor stack.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.HashLayout

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The handler joins the linked methods without changing either script. -/
def parts (i count : Nat) (sig pk : List UInt8) : List Segment :=
  let images := (EngineWitness.parts.drop 18).take 18 ++
    .image btcdRV64DupNBase btcdRV64DupN :: EngineWitness.parts.drop 36
  SplitFixture.parts i count sig pk (images.take 12 ++
    .image btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 :: images.drop 12)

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
theorem reload {m : Memory} {a : Word} {code : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count sig pk)[j]? = some (.image a code))
    (prior : Loaded live old m a code access) :
    Loaded live old (memory i count sig pk) a code access :=
  ⟨Segment.mapped ok idx, prior.2⟩

/-- The linked engine sees all allocation types and a disabled write barrier. -/
theorem setup : Setup permissions live old (memory i count sig pk) ∧
    StackSetup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.setup
  have s := EngineWitness.stackSetup
  refine ⟨⟨reload ok 21 rfl h.engine, reload ok 13 rfl h.jump, reload ok 11 rfl h.allocator,
    reload ok 35 rfl h.engineType, reload ok 33 rfl h.pairType, h.flag, h.protectedFlag,
    h.separate, ?_, h.frame, h.read, h.write, h.aligned⟩,
    reload ok 15 rfl s.jump, reload ok 12 rfl s.allocator, reload ok 31 rfl s.element⟩
  have zero : ∀ j : Nat, j < 8 →
      memory i count sig pk (btcdRV64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    Segment.installed (seg := .field btcdRV64Barrier 0) ok (Segment.listed (i := 41) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- The runtime guard leaves the linked DupN frame available. -/
theorem guard : readLE (memory i count sig pk) (Split.regs i pk 27 + 16) 8 = 0x7000 :=
  Segment.readField (i := 6) ok rfl

/-- Both parser methods use the original linked opcode and success tables. -/
theorem image : ParserImage permissions live (memory i count sig pk) old
    (Split.regs i pk 27) := by
  have h := EngineWitness.unlocking.image
  refine ⟨reload ok 24 rfl h.parser, reload ok 30 rfl h.next, h.guard, h.apart,
    by rw [guard ok]; decide, h.pointer, h.records, h.hits, ?_⟩
  exact live_rv64 (Segment.readField (i := 40) ok rfl)
    (Segment.records (i := 39) ok rfl) (Segment.mapped (i := 38) ok rfl)

/-- The actual opcodeHash160 text is mapped, executable and disjoint from the caller. -/
theorem handler : Loaded live old (memory i count sig pk)
    btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
    (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size) := by
  have fit : btcdRV64OpcodeHash160Base.toNat + btcdRV64OpcodeHash160.size ≤ 0x400000 := by
    decide +kernel
  have lo : 0x10000 ≤ btcdRV64OpcodeHash160Base.toNat := by decide
  refine ⟨Segment.mapped (i := 22) ok rfl, ⟨by decide, interval (by omega) ?_⟩,
    high (by decide) (by omega), separate (by decide) (by omega) (.inl (by decide))⟩
  intro x start last
  exact ⟨lo.trans start, last.trans_le fit⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.HashLayout
