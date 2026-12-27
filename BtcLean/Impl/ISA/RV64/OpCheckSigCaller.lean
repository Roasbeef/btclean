import BtcLean.Impl.ISA.RV64.EngineWitnessAbsent
import BtcLean.Impl.ISA.RV64.OpCheckSigCloses
import BtcLean.Impl.ISA.RV64.Responds

/-!
  # The caller of btcd's RV64 engine for a key script

  The caller runs NewEngine and then Execute. All facts are about the memory
  before NewEngine runs, except for the runtime's answers.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized)

/-- What the caller, the linked program and the runtime provide. -/
structure KeyEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (S V E : Service) (a : StackArea) (e fee : Nat) (m : Memory) (r : Nat → Word)
    (old ra : Word) {i count : Nat} {sigBytes pk : List UInt8}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sigBytes.length)
    (flags : Script.Flags) (ctx : SpendContext) (prior : List Script.Token)
    (sig key : Script.Token) : Prop where
  /-- The stack pointer of the caller. -/
  top : r 2 = old + 200
  /-- The return links are even. -/
  even : r 1 &&& ~~~1 = r 1 ∧ ra &&& ~~~1 = ra
  /-- The flags argument holds the consensus flags. -/
  mask : (r 15).truncate 32 = Spend.btcdFlagWord flags
  /-- The signature cache is one that the check allows. -/
  cache : SigCache.Allowed p V.allows (Far p live old) m (r 16)
  /-- The length of the locking script. -/
  size : r 11 = word pk.length
  /-- The unlocking script. -/
  unlocking : ParseInput p live m old (r 27) at_.script at_.cap sigBytes
  /-- The locking script. -/
  locking : ParseInput p live m old (r 27) (r 10) (r 12) pk
  /-- The transaction. -/
  spans : Spans (Far p live old) m (r 13)
  /-- Its parts are aligned. -/
  aligned : Aligned m (r 13)
  /-- Its sizes are valid. -/
  sized : Sized m (r 13)
  /-- It is the transaction of the spend. -/
  body : Spend.TxRead.body m (r 13) = ctx.tx.body
  /-- An active witness rule finds an empty witness. btcd needs the P2SH flag
  together with the witness flag. -/
  witness : flags.witness = true →
    flags.p2sh = true ∧ at_.WitnessFields live 0 ∧ BuildWitness.CheckImage p live m old
  /-- The linked code of the constructor, and the frame of the wrapper. -/
  setup : Setup p live old m
  /-- The tokenizer and its tables. -/
  parser : ParserImage p live m old (r 27)
  /-- The type of the stack slots. -/
  stack : StackSetup p live old m
  /-- The loop and Step. -/
  engine : Execute.Images p live old m
  /-- The method executeOpcode. -/
  execute : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
    (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
  /-- The dispatcher. -/
  dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
    (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
  /-- The stack drop and the final check. -/
  checks : DropImages p live old m ∧ CheckImages p live old m
  /-- The opcode with all its callees and constants. -/
  opcode : Images p H live old S V E a (r 27) m
  /-- The live bytes lie outside all frames. -/
  free : StackClear live old
  /-- The stack area of the opcode. -/
  depths : Depths p H S V E a ∧ e ≤ a.depth
  /-- The hash call covers its callees. -/
  covers : Digest.Covers p H S e fee
  /-- The runtime, the hash function and the secp256k1 package. -/
  calls : Calls p (Responds respond) H S V E e fee
  /-- The runtime allocates the engine and the pair of script slices. -/
  objects : Objects p live respond old r m
  /-- Both lie outside all frames. -/
  apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
    NewEngine.Clear old vm 440 ∧ NewEngine.Clear old pair 48
  /-- The runtime allocates both stacks. -/
  allocations : StackAllocations p live respond old r m
  /-- For every returned engine, the frames of Execute lie outside the objects,
  and the runtime answers the calls of Execute. -/
  later : ∀ vm pair main alt s, NewEngine.Returned p live respond old vm pair main alt r m
      at_.script (word sigBytes.length) at_.cap s →
    DisjointRead (dispatchBase old) 136 pair 48 ∧ DispatchStack p live old vm main ∧
      DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
      KeyCalls p live respond H S V E a m r old vm pair main ra at_.script at_.cap
        (prior.map Script.Token.byteSize).sum prior.length flags ctx pk sig key (invoke s ra)

end BtcLean.Impl.ISA.RV64.OpCheckSig
