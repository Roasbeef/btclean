import BtcLean.Impl.ISA.X86.ExecuteDropRuntime
import BtcLean.Impl.ISA.WitnessImages
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The x86-64 buildWitnessProgram frame

  Both the IsWitnessProgram call and the error conversion push
  a return link 96 bytes below the incoming stack pointer. The
  last argument spill stores the witness presence byte at offset
  64 above it. The constructor's own saved words are higher still.

  Checked claims:
  * The nested link, saved base pointer and incoming link lie
    within the same 161-byte frame.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory} {bytes : List UInt8}
  {sp vm data bp g fs : Word} {s t : State} {protect : Word → Prop}
  {respond : State → Option State}

/-- The two nested calls use the same stack slot. -/
def frame (sp : Word) : Word := sp - 96

/-- The incoming buildWitnessProgram return link is at offset 96. -/
theorem link (sp : Word) : frame sp + 96 = sp := BitVec.sub_add_cancel _ _

/-- The helper starts with both linked programs, a readable script
and receiver marker, and enough room for all stores and nested links. -/
structure Setup (p : Permissions) (protect : Word → Prop) (m : Memory)
    (sp g vm data : Word) (bytes : List UInt8) : Prop where
  /-- The linked method is mapped. -/
  build : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m
  /-- The method is executable. -/
  method : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size
  /-- The linked recognizer is mapped. -/
  check : Mapped btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram m
  /-- The recognizer is executable. -/
  test : UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size
  /-- The conversion entry is mapped. -/
  box : Mapped btcdAMD64ConvTBase btcdAMD64ConvT m
  /-- The conversion can execute. -/
  convert : UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size
  /-- The linked error interface table is present. -/
  table : Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab m
  /-- The stores cannot overwrite the error table. -/
  tableAway : DisjointRead (frame sp) 161 btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size
  /-- The stack slots are readable. -/
  read : UserSpan p.readable (frame sp) 161
  /-- The stack slots are writable. -/
  write : UserSpan p.writable (frame sp) 161
  /-- The stack check can read the goroutine's guard. -/
  guard : UserSpan p.readable (g + 16) 8
  /-- The stack check selects the ordinary prologue. -/
  room : (readLE m (g + 16) 8).toNat < sp.toNat
  /-- The P2SH marker is readable. -/
  marker : UserSpan p.readable (vm + 82) 1
  /-- The spills preserve the P2SH marker. -/
  safe : DisjointRead (frame sp) 161 (vm + 82) 1
  /-- The locking script is readable. -/
  script : UserSpan p.readable data bytes.length
  /-- The spills preserve the script. -/
  outside : DisjointRead (frame sp) 161 data bytes.length
  /-- Memory holds the actual locking bytes. -/
  contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec
  /-- The runtime preserves the helper epilogue. -/
  code : Span protect btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size
  /-- The runtime preserves the error interface table. -/
  itab : Span protect btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size
  /-- The runtime preserves the saved base pointer and incoming link. -/
  saved : Span protect (frame sp + 88) 16

/-- The linked return reaches NewEngine with the caller state,
the error table and a nonzero pointer to a copied error value. -/
def Returned (p : Permissions) (protect : Word → Prop) (sp : Word) (s t : State) : Prop :=
  t.pc = btcdAMD64NewEngineBase + 1707 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = s.regs 5 ∧
  t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 3) 63 0xad21c8 40 ∧
  Preserved protect (frame sp) 161 s.mem t.mem ∧
  DisjointRead (frame sp) 296 (t.regs 3) 24 ∧
  Tokenizer.Storage protect (fun a => a.toNat < 2 ^ 47 ∧ p.readable a) (t.regs 3) 24

/-- A checked conversion and the final decoded RET form a single
execution through the helper, with precisely one runtime response. -/
def ViaBuild (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (s t : State) : Prop :=
  ∃ before, Execute.ViaConversion p protect respond (btcdAMD64BuildWitnessProgramBase + 565)
      63 0xad21c8 40 s before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t

end BtcLean.Impl.ISA.X86.BuildWitness
