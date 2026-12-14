import BtcLean.Impl.ISA.Spend.PushExample
import BtcLean.Impl.ISA.X86.EngineWitnessSetup

/-!
  # The AMD64 btcd fixture with two pushes

  Use the shared five-byte locking script, input pointers and
  scriptSig fields. The code, stack and initialized data have
  exactly the same addresses as in the OP_1 example.

  Checked claims:
  * The memory segments do not overlap. The selected input fields
    and both parser images have the stated contents.
  * The constructor can call the allocators and parser in this
    memory with the original guard and initialized opcode table.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Push

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 16384

/-- Only the length and capacity of the locking slice change. -/
def regs : Nat → Word
  | 1 | 3 => word Spend.PushExample.bytes.length
  | i => EngineWitness.regs i

/-- The linked images follow the common script and caller data. -/
def parts : List Segment :=
  Spend.PushExample.parts ++ EngineWitness.parts.drop 18

/-- All segments are ordered and nonoverlapping. -/
theorem ordered : Segment.ordered 0 parts = true := by decide +kernel

/-- The constructor and Execute share one initial memory. -/
def memory : Memory := Segment.load parts

/-- The transaction has three input pointers, the first of which
selects a nil unlocking script. -/
def entry : Spend.Entry (UserSpan permissions.readable) memory old (regs 7) (regs 6) 0 3 0 :=
  Spend.PushExample.entry ordered (fun _ _ low => readable (low.trans (by decide)))

/-- The original image permissions and live regions apply to every
segment installed again at the same address. -/
theorem reload {a : Word} {bytes : Array (BitVec 8)} {access : Prop}
    (i : Nat) (idx : parts[i]? = some (.image a bytes))
    (prior : Loaded live old EngineWitness.memory a bytes access) :
    Loaded live old memory a bytes access :=
  ⟨Segment.mapped ordered idx, prior.2⟩

private theorem disabled : readLE memory btcdAMD64Barrier 4 = 0 := by
  have zero : ∀ i : Nat, i < 8 → memory (btcdAMD64Barrier + BitVec.ofNat 64 i) =
      ((0 : Word) >>> (8 * i)).truncate 8 :=
    Segment.installed (seg := .field btcdAMD64Barrier 0) ordered
      (Segment.listed (i := 45) rfl)
  simp (disch := decide) only [readLE, zero]
  rfl

/-- The constructor can allocate the engine and script pair. -/
theorem setup : Setup permissions live old memory := by
  have h := EngineWitness.setup
  exact ⟨reload 26 rfl h.engine, reload 19 rfl h.allocator, reload 38 rfl h.engineType,
    reload 36 rfl h.pairType, h.flag, h.protectedFlag, h.separate, disabled, h.frame,
    h.read, h.write⟩

/-- The slice allocator and its element descriptor are available. -/
theorem stackSetup : StackSetup permissions live old memory := by
  have h := EngineWitness.stackSetup
  exact ⟨reload 20 rfl h.allocator, reload 34 rfl h.element⟩

/-- The parser and tokenizer see their code, guard and all 256
initialized opcode records. -/
theorem parser : ParserImage permissions live memory old (regs 14) := by
  have h := EngineWitness.unlocking.image
  have guard : readLE memory (regs 14 + 16) 8 = 0x7000 :=
    Segment.readField (i := 16) ordered rfl
  exact ⟨reload 28 rfl h.parser, reload 33 rfl h.next, h.guard, h.apart,
    by rw [guard]; decide, h.pointer, h.records, h.hits,
    live_amd64 (Segment.readField (i := 44) ordered rfl)
      (Segment.records (i := 43) ordered rfl) (Segment.mapped (i := 42) ordered rfl)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Push
