import BtcLean.Impl.ISA.X86.EngineWitnessSplit
import BtcLean.Impl.ISA.X86.ExecuteDupSpend

/-!
  # Caller memory for a locking OP_DUP on x86-64 btcd

  The extra helper text fits between DropN and Next. Keeping a
  separate segment list preserves the previous two-script fixture.

  Checked claims:
  * Both scripts and all selected input fields fit the caller layout.
  * The helper, constructor and parser use the pinned linked images.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.DupLayout

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate interval outside window)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig pk : List UInt8}

/-- The ordinary script pair and caller link precede the linked text.
The two user scripts are independent of the helper image. -/
def parts (i count : Nat) (sig pk : List UInt8) : List Segment :=
  SplitFixture.parts i count sig pk (Sequence.images.take 15 ++
    .image btcdAMD64DupNBase btcdAMD64DupN :: Sequence.images.drop 15)

/-- The installed segments are disjoint, including the added text. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21)
    (small : sig.length ≤ 10000) (size : pk.length ≤ 10000) :
    Segment.ordered 0 (parts i count sig pk) = true :=
  SplitFixture.ordered valid fit small size (by decide +kernel)

/-- Both linked calls see the same initialized memory. -/
def memory (i count : Nat) (sig pk : List UInt8) : Memory :=
  Segment.load (parts i count sig pk)

/-- The selected input supplies the unlocking header with its actual length. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (small : sig.length ≤ 10000) (size : pk.length ≤ 10000) :
    Spend.Entry (UserSpan permissions.readable) (memory i count sig pk) old
      (Split.regs i pk 7) (Split.regs i pk 6) i count sig.length :=
  SplitFixture.entry valid fit (ordered valid fit small size)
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
      (Segment.listed (i := 38) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- Both object allocations and the constructor frame are available. -/
theorem setup (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Setup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.setup
  exact ⟨reload ok 18 rfl h.engine, reload ok 11 rfl h.allocator,
    reload ok 31 rfl h.engineType, reload ok 29 rfl h.pairType, h.flag,
    h.protectedFlag, h.separate, disabled ok, h.frame, h.read, h.write⟩

/-- The stack allocator and element descriptor are present. -/
theorem stackSetup (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    StackSetup permissions live old (memory i count sig pk) := by
  have h := EngineWitness.stackSetup
  exact ⟨reload ok 12 rfl h.allocator, reload ok 27 rfl h.element⟩

/-- Both parser images, the guard and the complete opcode table are initialized. -/
theorem parser (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    ParserImage permissions live (memory i count sig pk) old (Split.regs i pk 14) := by
  have h := EngineWitness.unlocking.image
  have guard : readLE (memory i count sig pk) (Split.regs i pk 14 + 16) 8 = 0x7000 :=
    Segment.readField (i := 6) ok rfl
  exact ⟨reload ok 20 rfl h.parser, reload ok 26 rfl h.next, h.guard, h.apart,
    by rw [guard]; decide, h.pointer, h.records, h.hits,
    live_amd64 (Segment.readField (i := 37) ok rfl)
      (Segment.records (i := 36) ok rfl) (Segment.mapped (i := 35) ok rfl)⟩

/-- The entire DupN image is executable, protected and above the stack. -/
theorem helper (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    Loaded live old (memory i count sig pk) btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan permissions.executable btcdAMD64DupNBase btcdAMD64DupN.size) := by
  have lo : 0x400000 ≤ btcdAMD64DupNBase.toNat := by decide
  have hi : btcdAMD64DupNBase.toNat + btcdAMD64DupN.size ≤ 0x800000 := by decide +kernel
  refine ⟨Segment.mapped (i := 25) ok rfl, interval (by omega) ?_,
    high (by decide) (by omega), separate (by decide) (by omega) (.inl (by decide))⟩
  intro x start last
  exact ⟨by omega, lo.trans start, last.trans_le hi⟩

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
    reload ok 19 rfl (text 27 rfl (by decide +kernel)),
    reload ok 34 rfl (descriptor 41 rfl (by decide +kernel)), readable (by decide)⟩

/-- The linked DropN code and its conversion data are available. -/
theorem dropCode (ok : Segment.ordered 0 (parts i count sig pk) = true) :
    DropImages permissions live old (memory i count sig pk) :=
  ⟨reload ok 24 rfl (text 32 rfl (by decide +kernel)),
    reload ok 10 rfl (text 18 rfl (by decide +kernel)),
    reload ok 33 rfl (descriptor 40 rfl (by decide +kernel))⟩

end BtcLean.Impl.ISA.X86.EngineWitness.DupLayout
