import BtcLean.Impl.ISA.X86.EngineBuilt
import BtcLean.Impl.ISA.X86.LoopArrival
import BtcLean.Impl.ISA.X86.LoopSpendJob

/-!
  # The caller of btcd's NewEngine and Execute on x86-64

  The caller runs NewEngine and then Execute. All facts are about the memory
  before NewEngine runs, except for the runtime's answers to the constructor. The
  two scripts can be any scripts.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Spend.TxRead (Aligned Sized Spans)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext isPayToScriptHash)

/-- What the caller, the linked program and the runtime provide until NewEngine
returns. The runtime protects the set `live`, and `I` is the part of it that
Execute needs. The stack area `a` of the loop begins 56 bytes below the return
address of Execute. The heap has `room` bytes left when NewEngine returns. -/
structure EngineCaller (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs ra : Word)
    {i count : Nat} {sig pk : List UInt8}
    (at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length)
    (flags : Script.Flags) (ctx : SpendContext) : Prop where
  /-- The stack pointer of the caller. -/
  top : r 4 = old + 200
  /-- The register that Go keeps at zero. -/
  zero : r 46 = 0 ∧ r 47 = 0
  /-- The return links are user addresses. -/
  link : (readLE m (r 4) 8).toNat < 2 ^ 47 ∧ ra.toNat < 2 ^ 47
  /-- The flags argument holds the consensus flags. -/
  mask : (r 8).truncate 32 = Spend.btcdFlagWord flags
  /-- There is no signature cache. -/
  nocache : r 9 = 0
  /-- The length of the locking script. -/
  size : r 3 = word pk.length
  /-- The unlocking script. -/
  unlocking : ParseInput p live m old (r 14) at_.script at_.cap sig
  /-- The locking script. -/
  locking : ParseInput p live m old (r 14) (r 0) (r 1) pk
  /-- btcd rejects longer scripts. -/
  short : sig.length ≤ 10000 ∧ pk.length ≤ 10000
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
  /-- The function that looks for other opcodes than pushes. -/
  scanner : PushImage p live m old
  /-- The type of the stack slots. -/
  stack : StackSetup p live old m
  /-- The live bytes lie outside all frames. -/
  free : StackClearAt true live old
  /-- The runtime allocates the engine and the pair of script slices. -/
  objects : Objects p live respond old fs r f m
  /-- The engine lies outside all frames. -/
  engine : ∀ vm t, ViaObject p live respond old (r 14) fs (btcdAMD64NewEngineBase + 261)
    btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t →
    ClearAt true old vm 440
  /-- So does the pair. -/
  array : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t → ClearAt true old pair 48
  /-- The runtime allocates both stacks. -/
  allocations : StackAllocations p live respond old fs r f m
  /-- The inputs of Execute are live and outside the frame of NewEngine. -/
  inputs : ∀ x, I x → live x ∧ 296 ≤ (x - old).toNat
  /-- Both scripts are inputs. -/
  scripts : Span I at_.script sig.length ∧ Span I (r 0) pk.length
  /-- The transaction is an input. -/
  spans : Spans (Seen p I) m (r 7)
  /-- Its parts are aligned. -/
  lined : Aligned m (r 7)
  /-- Its scripts fit their capacities. -/
  sized : Sized m (r 7)
  /-- It is the transaction of the Script rule, and `i` is the signed input. -/
  body : ctx.tx.body = Spend.TxRead.body m (r 7) ∧ i = ctx.index
  /-- The place of the stack area. -/
  area : a.sp = old + 144 ∧ 64 ≤ a.top
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ vm pair main alt s, Built (flags.p2sh && isPayToScriptHash pk) p live respond old fs
      vm pair main alt r f m at_.script (word sig.length) at_.cap s →
    Loop.Arrival p H a (r 14) I vm pair main alt s.mem ∧ room ≤ H.room s.mem

end BtcLean.Impl.ISA.X86.NewEngine
