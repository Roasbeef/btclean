import BtcLean.Impl.ISA.RV64.EnginePushComplete
import BtcLean.Impl.ISA.RV64.Responds
import BtcLean.Impl.ISA.RV64.ScriptHashArrive
import BtcLean.Impl.ISA.RV64.ScriptHashSignature
import BtcLean.Impl.ISA.Spend.AnswerVerdict

/-!
  # The premises of a P2SH spend on btcd for RV64

  A caller runs NewEngine and then Execute. This record lists what the proof
  assumes about the arguments, the linked code, the Go runtime and the hash and
  signature packages. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word record)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized)
open BtcLean.Impl.ISA.RV64.Execute (base)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The premises of a call of NewEngine and Execute for a P2SH output. The set
`live` is what the runtime protects during NewEngine, and `I` the part of it
that Execute needs. -/
structure HashEntry (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (S V E : Service) (depth e fee e' fee' k budget : Nat) (m : Memory)
    (r : Nat → Word) (old ra : Word) {i count : Nat} {unlocking : List UInt8}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count unlocking.length)
    (digest : List UInt8) (flags : Script.Flags) (ctx : SpendContext) (need : Nat)
    (sig redeem : Script.Token) : Prop where
  /-- The stack pointer of the caller. -/
  top : r 2 = old + 200
  /-- The return links are even. -/
  even : r 1 &&& ~~~1 = r 1 ∧ ra &&& ~~~1 = ra
  /-- The flags argument holds the consensus flags. -/
  mask : (r 15).truncate 32 = Spend.btcdFlagWord flags
  /-- The P2SH rule is on, and the witness rule is off. -/
  rules : flags.p2sh = true ∧ flags.witness = false
  /-- The signature cache is one that the check allows. -/
  cache : SigCache.Allowed p V.allows (OpCheckSig.Far p I old) m (r 16)
  /-- The length of the locking script. -/
  size : r 11 = word (Spend.payToScriptHashScript digest).length
  /-- The hash has 20 bytes. -/
  hash : digest.length = 20
  /-- The unlocking script. -/
  unlockAt : ParseInput p live m old (r 27) at_.script at_.cap unlocking
  /-- The locking script. -/
  lockAt : ParseInput p live m old (r 27) (r 10) (r 12) (Spend.payToScriptHashScript digest)
  /-- The unlocking script is within the size limit. -/
  short : unlocking.length ≤ 10000
  /-- The linked code of the constructor, and the frame of the wrapper. -/
  setup : Setup p live old m
  /-- The tokenizer and its tables. -/
  parser : ParserImage p live m old (r 27)
  /-- The method that looks for other opcodes than pushes. -/
  scanner : PushImage p live m old
  /-- The type of the stack slots. -/
  stack : StackSetup p live old m
  /-- The live bytes lie outside all frames. -/
  free : StackClear live old
  /-- The transaction argument of the constructor. -/
  source : Transaction p live old (r 13)
  /-- The runtime allocates the engine and the pair of script slices. -/
  objects : NewEngine.Objects p live respond old r m
  /-- The engine lies outside all frames. -/
  engine : ∀ vm t, ViaObject p live respond old (r 27) (btcdRV64NewEngineBase + 226)
    btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t →
    NewEngine.Clear old vm 440
  /-- So does the pair. -/
  array : ∀ vm pair t, ViaPair p live respond old vm pair r m t → NewEngine.Clear old pair 48
  /-- The runtime allocates both stacks. -/
  allocations : StackAllocations p live respond old r m
  /-- The inputs of Execute are live and outside the frame of NewEngine. -/
  inputs : ∀ x, I x → live x ∧ 296 ≤ (x - old).toNat
  /-- Both scripts are inputs. -/
  scripts : Span I at_.script unlocking.length ∧
    Span I (r 10) (Spend.payToScriptHashScript digest).length
  /-- The transaction is an input. -/
  spans : Spans (OpCheckSig.Far p I old) m (r 13)
  /-- Its parts are aligned. -/
  aligned : Aligned m (r 13)
  /-- Its scripts fit their capacities. -/
  sized : Sized m (r 13)
  /-- It is the transaction of the spend. -/
  body : Spend.TxRead.body m (r 13) = ctx.tx.body
  /-- The code between the scripts. -/
  tools : Tools p I m
  /-- The code of OP_HASH160 and OP_EQUAL. -/
  handlers : Handlers p I m
  /-- The code and data of OP_CHECKSIG. -/
  images : OpCheckSig.Images p H I old S V E (checkArea old depth) (r 27) m
  /-- The stack depths of OP_CHECKSIG. -/
  depths : OpCheckSig.Depths p H S V E (checkArea old depth)
  /-- The stack area covers the deepest calls of the three opcodes. -/
  deep : (432 ≤ depth ∧ 288 + e ≤ depth ∧ 296 + k ≤ depth) ∧ 1232 + e' ≤ depth
  /-- The opcode tables. -/
  opcodes : Tables p I at_.script unlocking m
  /-- The records of all opcodes can be read. -/
  table : ∀ op, DataAccess p.readable (record btcdRV64OpcodesBase op + 24) 8
  /-- The Go runtime, Hash160, the hash functions and the secp256k1 package. -/
  services : Services p (Responds respond) H S V E e fee e' fee' k
  /-- For every returned engine, the heap and the stack are ready for Execute.
  The scripts need `need` units of the heap, and OP_CHECKSIG needs `budget`. -/
  later : ∀ vm pair main alt s, ReturnedHash p live respond old vm pair main alt r m at_.script
      (word unlocking.length) at_.cap s →
    Execute.World p H (fun x => I x ∨ Inner pair 48 x) s.mem old (r 27) vm pair main depth ∧
      need ≤ H.room s.mem ∧
      ∀ arr data cap heap slices, Spend.TxRead.body heap (vm + 8) = ctx.tx.body →
        OpCheckSig.checkCost H S V E (checkArea old depth)
          (redeemCall (r 27) vm arr data cap slices ctx.index) redeem.data sig.data heap +
            H.charge 1 ≤ budget

end BtcLean.Impl.ISA.RV64.ScriptHash
