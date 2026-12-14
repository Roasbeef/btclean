import BtcLean.Impl.ISA.X86.EngineWitnessHashCall

/-!
  # The x86-64 btcd prefix with the hash handler in memory

  The linked handler fits between NewEngine and dispatchOpcode.
  Its installation shifts all later code and data indices by one.
  The earlier script fixtures and their segment numbers remain intact.

  Checked claims:
  * The complete image list is ordered and contains opcodeHash160.
  * The constructor and subsequent Step find their code and tables.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.HashLayout

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate interval outside window)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig pk : List UInt8}

/-- Install the hash handler between its linked neighbors in the
text list used by the checked OP_DUP caller. -/
def images : List Segment :=
  let images := Sequence.images.take 15 ++
    .image btcdAMD64DupNBase btcdAMD64DupN :: Sequence.images.drop 15
  images.take 9 ++
    .image btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 :: images.drop 9

/-- The caller's selected input and both scripts precede the images. -/
def parts (i count : Nat) (sig pk : List UInt8) : List Segment :=
  SplitFixture.parts i count sig pk images

/-- The installed segments are disjoint, including the added text. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21)
    (small : sig.length ≤ 10000) (size : pk.length ≤ 10000) :
    Segment.ordered 0 (parts i count sig pk) = true :=
  SplitFixture.ordered valid fit small size (by decide +kernel)

/-- The constructor and both scripts use the same initialized memory. -/
def memory (i count : Nat) (sig pk : List UInt8) : Memory :=
  Segment.load (parts i count sig pk)

/-- The selected input supplies the unlocking header with its actual length. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (small : sig.length ≤ 10000) (size : pk.length ≤ 10000) :
    Spend.Entry (UserSpan permissions.readable) (memory i count sig pk) old
      (Split.regs i pk 7) (Split.regs i pk 6) i count sig.length :=
  SplitFixture.entry valid fit (ordered valid fit small size)
    (fun _ _ hi => readable (hi.trans (by decide)))

/-- A previously installed symbol retains its permissions and
protection at its new index in this layout. -/
theorem reload {m : Memory} (ok : Segment.ordered 0 (parts i count sig pk) = true)
    {a : Word} {text : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count sig pk)[j]? = some (.image a text))
    (prior : Loaded live old m a text access) :
    Loaded live old (memory i count sig pk) a text access :=
  ⟨Segment.mapped ok idx, prior.2⟩

private theorem disabled (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    readLE (memory i count sig pk) btcdAMD64Barrier 4 = 0 := by
  have zero : ∀ j : Nat, j < 8 → memory i count sig pk (btcdAMD64Barrier + BitVec.ofNat 64 j) =
      ((0 : Word) >>> (8 * j)).truncate 8 :=
    Segment.installed (seg := .field btcdAMD64Barrier 0) ok
      (Segment.listed (i := 39) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- The linked hash routine is mapped and executable on the
initial image, outside the constructor frame. -/
theorem handler (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Loaded live old (memory i count sig pk) btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size) := by
  have lo : 0x400000 ≤ btcdAMD64OpcodeHash160Base.toNat := by decide
  have hi : btcdAMD64OpcodeHash160Base.toNat + btcdAMD64OpcodeHash160.size ≤ 0x800000 := by
    decide +kernel
  refine ⟨Segment.mapped (i := 19) ok rfl, interval (by omega) ?_,
    high (by decide) (by omega), separate (by decide) (by omega) (.inl (by decide))⟩
  intro x start last
  exact ⟨by omega, lo.trans start, last.trans_le hi⟩

/-- Both object allocations and the constructor frame are available. -/
theorem setup (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Setup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.setup
  exact ⟨reload ok 18 rfl h.engine, reload ok 11 rfl h.allocator,
    reload ok 32 rfl h.engineType, reload ok 30 rfl h.pairType, h.flag,
    h.protectedFlag, h.separate, disabled ok, h.frame, h.read, h.write⟩

/-- The stack allocator and element descriptor are present. -/
theorem stackSetup (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    StackSetup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.stackSetup
  exact ⟨reload ok 12 rfl h.allocator, reload ok 28 rfl h.element⟩

/-- Both parser images, the guard and the complete opcode table are initialized. -/
theorem parser (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    ParserImage permissions live (memory i count sig pk) old (Split.regs i pk 14) := by
  have h := EngineWitness.unlocking.image
  have guard : readLE (memory i count sig pk) (Split.regs i pk 14 + 16) 8 = 0x7000 :=
    Segment.readField (i := 6) ok rfl
  exact ⟨reload ok 21 rfl h.parser, reload ok 27 rfl h.next, h.guard, h.apart,
    by rw [guard]; decide, h.pointer, h.records, h.hits,
    live_amd64 (Segment.readField (i := 38) ok rfl)
      (Segment.records (i := 37) ok rfl) (Segment.mapped (i := 36) ok rfl)⟩

open BtcLean.Impl.ISA.X86.Execute

/-- The images for Execute, its loop and Step are installed. -/
theorem executeCode (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Images permissions live old (memory i count sig pk) :=
  ⟨reload ok 16 rfl (text 24 rfl (by decide +kernel)),
    reload ok 17 rfl (text 25 rfl (by decide +kernel)),
    reload ok 15 rfl (text 23 rfl (by decide +kernel))⟩

/-- The caller has both opcode dispatch functions and the indexed table. -/
theorem dispatchCode (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    DispatchImages permissions live old (memory i count sig pk) :=
  ⟨reload ok 13 rfl (text 21 rfl (by decide +kernel)),
    reload ok 20 rfl (text 27 rfl (by decide +kernel)),
    reload ok 35 rfl (descriptor 41 rfl (by decide +kernel)), readable (by decide)⟩

/-- The linked DropN code and its conversion data are available. -/
theorem dropCode (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    DropImages permissions live old (memory i count sig pk) :=
  ⟨reload ok 25 rfl (text 32 rfl (by decide +kernel)),
    reload ok 10 rfl (text 18 rfl (by decide +kernel)),
    reload ok 34 rfl (descriptor 40 rfl (by decide +kernel))⟩

end BtcLean.Impl.ISA.X86.EngineWitness.HashLayout
