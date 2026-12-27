import BtcLean.Impl.ISA.LoopArrival
import BtcLean.Impl.ISA.RV64.EngineBuilt
import BtcLean.Impl.ISA.RV64.EngineRedeemStack
import BtcLean.Impl.ISA.RV64.EngineWitnessAbsent
import BtcLean.Impl.ISA.RV64.LoopSupplies
import BtcLean.Impl.ISA.RV64.SignatureImage

/-!
  # The caller of btcd's NewEngine and Execute on RV64

  The caller runs NewEngine and then Execute. All facts are about the memory
  before NewEngine runs, except for the runtime's answers to the constructor. The
  two scripts can be any scripts.

  Checked claims:
  * The flags argument of NewEngine has the consensus rules, and the policy rules
    that the constructor tests are off.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop (Arrival)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Loop (LoopImage)
open BtcLean.Impl.ISA.Spend.TxRead (Aligned Sized Spans)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext isPayToScriptHash)

/-- What the caller, the linked program and the runtime provide until NewEngine
returns. The runtime protects the set `live`, and `I` is the part of it that
Execute needs. The stack area `a` of the loop begins 40 bytes below the stack
pointer of the caller. The heap has `room` bytes left when NewEngine returns. The
relation `rest` says which runtime calls NewEngine makes after its four
allocations. The hash and signature calls are `S`, `V` and `E`. -/
structure EngineCaller (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (rest : State → State → Prop) (S V E : Service) (H : GoHeap) (a : StackArea) (room : Nat)
    (m : Memory) (r : Nat → Word) (old : Word) {i count : Nat} {sig pk : List UInt8}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length)
    (flags : Script.Flags) (ctx : SpendContext) : Prop where
  /-- The stack pointer of the caller. -/
  top : r 2 = old + 200
  /-- The return address is even. -/
  link : r 1 &&& ~~~1 = r 1
  /-- The goroutine has a stack limit that can be read. -/
  guard : DataAccess p.readable (r 27 + 16) 8
  /-- The flags argument holds the consensus flags. -/
  mask : (r 15).truncate 32 = Spend.btcdFlagWord flags
  /-- The signature cache is one that the check allows. -/
  cache : SigCache.Allowed p V.allows (Seen p I) m (r 16)
  /-- The length of the locking script. -/
  size : r 11 = word pk.length
  /-- The unlocking script. -/
  unlocking : ParseInput p live m old (r 27) at_.script at_.cap sig
  /-- The locking script. -/
  locking : ParseInput p live m old (r 27) (r 10) (r 12) pk
  /-- btcd rejects longer scripts. -/
  short : sig.length ≤ 10000 ∧ pk.length ≤ 10000
  /-- The header of the transaction. -/
  source : Transaction p live old (r 13)
  /-- With an active witness rule btcd needs the P2SH flag, the witness of the
  input and the functions that look for a witness program. -/
  witness : flags.witness = true → flags.p2sh = true ∧
    at_.WitnessFields live (ctx.tx.inputWitness i).length ∧ BuildWitness.CheckImage p live m old
  /-- For a P2SH output it then also needs the function that finds the redeem script,
  and more stack. -/
  wrapped : flags.witness = true → isPayToScriptHash pk = true →
    RedeemStack p live respond m r old ∧
      Loaded live old m btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData
        (TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
  /-- The linked code of the constructor, and the frame. -/
  setup : Setup p live old m
  /-- The tokenizer and its tables. -/
  parser : ParserImage p live m old (r 27)
  /-- The function that looks for other opcodes than pushes. -/
  scanner : PushImage p live m old
  /-- The type of the stack slots. -/
  stack : StackSetup p live old m
  /-- The live bytes lie outside all frames. -/
  free : StackClear live old
  /-- The runtime allocates the engine and the pair of script slices. -/
  objects : Objects p live respond old r m
  /-- The engine lies outside all frames. -/
  engine : ∀ vm t, ViaObject p live respond old (r 27) (btcdRV64NewEngineBase + 226)
    btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t →
    Clear old vm 440
  /-- So does the pair. -/
  array : ∀ vm pair t, ViaPair p live respond old vm pair r m t → Clear old pair 48
  /-- The runtime allocates both stacks. -/
  allocations : StackAllocations p live respond old r m
  /-- The inputs of Execute are live and outside the frame of NewEngine. -/
  inputs : ∀ x, I x → live x ∧ 296 ≤ (x - old).toNat
  /-- The linked image of the loop. -/
  image : LoopImage p I m
  /-- The image of the signature opcodes. -/
  checks : SignatureImage p S V E I m
  /-- Both scripts are inputs. -/
  scripts : Span I at_.script sig.length ∧ Span I (r 10) pk.length
  /-- The transaction is an input. -/
  spans : Spans (Seen p I) m (r 13)
  /-- Its parts are aligned. -/
  lined : Aligned m (r 13)
  /-- Its scripts fit their capacities. -/
  sized : Sized m (r 13)
  /-- It is the transaction of the Script rule, and `i` is the signed input. -/
  body : ctx.tx.body = Spend.TxRead.body m (r 13) ∧ ctx.index = i
  /-- The place of the stack area. -/
  area : a.sp = old + 160 ∧ 48 ≤ a.top
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ hash g vm pair main alt s, Built hash g rest p live respond old vm pair main alt r m
    at_.script (word sig.length) at_.cap s →
      Arrival p H a (r 27) I vm pair main alt s.mem ∧ room ≤ H.room s.mem

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea} {room : Nat}
  {m : Memory} {r : Nat → Word} {old : Word} {i count : Nat} {sig pk : List UInt8}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}
  {flags : Script.Flags} {ctx : SpendContext}

/-- The bits of the flags argument that NewEngine tests. The flags for a clean
stack, a push-only input script and minimal data are policy rules, and they are
off. -/
theorem EngineCaller.bits
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx) :
    ((r 15).truncate 32).zeroExtend 64 &&& 32 = (0 : Word) ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 1024 = (0 : Word) ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 256 = (0 : Word) ∧
      (((r 15).truncate 32).zeroExtend 64 &&& 4096 = (0 : Word) ↔ flags.witness = false) ∧
      (((r 15).truncate 32).zeroExtend 64 &&& 1 = (0 : Word) ↔ flags.p2sh = false) := by
  rw [h.mask]
  generalize flags = f
  cases f
  decide +revert +kernel

end BtcLean.Impl.ISA.RV64.NewEngine
