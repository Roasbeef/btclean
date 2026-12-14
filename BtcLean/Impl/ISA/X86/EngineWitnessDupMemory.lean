import BtcLean.Impl.ISA.X86.EngineWitnessDupLayout

/-!
  # Caller memory for a locking OP_DUP on x86-64 btcd

  The extra helper text fits between DropN and Next. Keeping a
  separate segment list preserves the previous two-script fixture.

  Checked claims:
  * Both scripts and all selected input fields fit the caller layout.
  * The helper, constructor and parser use the pinned linked images.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate interval outside window)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig : List UInt8}

/-- The ordinary script pair and caller link precede the linked text.
The locking program is exactly the byte OP_DUP. -/
def parts (i count : Nat) (sig : List UInt8) : List Segment :=
  DupLayout.parts i count sig [118]

/-- The installed segments are disjoint, including the added text. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21) (small : sig.length ≤ 10000) :
    Segment.ordered 0 (parts i count sig) = true :=
  DupLayout.ordered valid fit small (by decide)

/-- Both linked calls see the same initialized memory. -/
def memory (i count : Nat) (sig : List UInt8) : Memory :=
  DupLayout.memory i count sig [118]

/-- The selected input supplies the unlocking header with its actual length. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (small : sig.length ≤ 10000) :
    Spend.Entry (UserSpan permissions.readable) (memory i count sig) old
      (Split.regs i [118] 7) (Split.regs i [118] 6) i count sig.length :=
  DupLayout.entry valid fit small (pk := [118]) (by decide)

/-- Installing an image in this memory preserves its original access,
liveness and separation from the constructor. -/
theorem reload (ok : Segment.ordered 0 (parts i count sig) = true)
    {a : Word} {text : Array (BitVec 8)} {access : Prop}
    (j : Nat) (idx : (parts i count sig)[j]? = some (.image a text))
    (prior : Loaded live old EngineWitness.memory a text access) :
    Loaded live old (memory i count sig) a text access :=
  DupLayout.reload ok j idx prior

/-- Both object allocations and the constructor frame are available. -/
theorem setup (ok : Segment.ordered 0 (parts i count sig) = true) :
    Setup permissions live old (memory i count sig) :=
  DupLayout.setup ok

/-- The stack allocator and element descriptor are present. -/
theorem stackSetup (ok : Segment.ordered 0 (parts i count sig) = true) :
    StackSetup permissions live old (memory i count sig) :=
  DupLayout.stackSetup ok

/-- Both parser images, the guard and the complete opcode table are initialized. -/
theorem parser (ok : Segment.ordered 0 (parts i count sig) = true) :
    ParserImage permissions live (memory i count sig) old (Split.regs i [118] 14) :=
  DupLayout.parser ok

/-- The entire DupN image is executable, protected and above the stack. -/
theorem helper (ok : Segment.ordered 0 (parts i count sig) = true) :
    Loaded live old (memory i count sig) btcdAMD64DupNBase btcdAMD64DupN
      (UserSpan permissions.executable btcdAMD64DupNBase btcdAMD64DupN.size) :=
  DupLayout.helper ok

end BtcLean.Impl.ISA.X86.EngineWitness.Dup
