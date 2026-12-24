import BtcLean.Impl.ISA.X86.EngineWitnessAbsent
import BtcLean.Impl.ISA.X86.ExecuteKeyScript

/-!
  # The caller of btcd's x86-64 engine for a key script

  The caller runs NewEngine and then Execute. All facts are about the memory
  before NewEngine runs, except for the runtime's answers and the runs of
  opcodeCheckSig.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine

/-- What the caller, the linked program and the runtime provide. -/
structure KeyEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    {sigBytes pk : List UInt8}
    (at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sigBytes.length)
    (flags : Script.Flags) (answer : Except Script.ScriptError Bool) (prior : List Script.Token)
    (sig key : Script.Token) : Prop where
  /-- The stack pointer of the caller. -/
  top : r 4 = old + 200
  /-- The register that Go keeps at zero. -/
  zero : r 46 = 0 ∧ r 47 = 0
  /-- The return links are user addresses. -/
  link : (readLE m (r 4) 8).toNat < 2 ^ 47 ∧ ra.toNat < 2 ^ 47
  /-- The flags argument holds the consensus flags. -/
  mask : (r 8).truncate 32 = Spend.btcdFlagWord flags
  /-- The length of the locking script. -/
  size : r 3 = word pk.length
  /-- The unlocking script. -/
  unlocking : ParseInput p live m old (r 14) at_.script at_.cap sigBytes
  /-- The locking script. -/
  locking : ParseInput p live m old (r 14) (r 0) (r 1) pk
  /-- The header of the transaction. -/
  source : Transaction p live old (r 7)
  /-- An active witness rule finds an empty witness. btcd needs the P2SH flag
  together with the witness flag. -/
  witness : flags.witness = true → flags.p2sh = true ∧ at_.WitnessFields live 0 ∧
    Loaded live old m btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram
      (UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size) ∧
    Loaded live old m btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram
      (UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)
  /-- The linked code of the constructor, and the frame of the wrapper. -/
  setup : Setup p live old m
  /-- The tokenizer and its tables. -/
  parser : ParserImage p live m old (r 14)
  /-- The type of the stack slots. -/
  stack : StackSetup p live old m
  /-- The loop and Step. -/
  engine : Images p live old m
  /-- The method executeOpcode and the dispatcher. -/
  dispatch : DispatchImages p live old m
  /-- The stack drop and the final check. -/
  checks : DropImages p live old m ∧ CheckImages p live old m
  /-- The live bytes lie outside all frames. -/
  free : StackClearAt true live old
  /-- The runtime allocates the engine and the pair of script slices. -/
  objects : Objects p live respond old fs r f m
  /-- Both lie outside all frames. -/
  apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
    ClearAt true old vm 440 ∧ ClearAt true old pair 48
  /-- The runtime allocates both stacks. -/
  allocations : StackAllocations p live respond old fs r f m
  /-- For every returned engine, the frames of Execute lie outside the objects,
  the runtime answers the calls of Execute, and the opcode returns the answer. -/
  later : ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m
      at_.script (word sigBytes.length) at_.cap s →
    DisjointRead main (24 * 1003) (child old) 440 ∧ DupFrame p live old vm main 1003 ∧
      DisjointRead (dupBase (child old)) 148 pair 48 ∧
      KeyRuns p live respond m old fs vm pair main ra at_.script at_.cap r sigBytes pk
        (pushWidth prior) prior.length flags answer sig key s

end BtcLean.Impl.ISA.X86.Execute
