import BtcLean.Impl.ISA.RV64.ProgramBuilt
import BtcLean.Impl.ISA.RV64.ProgramExecute
import BtcLean.Impl.ISA.RV64.Responds
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun

/-!
  # The premises of a P2WPKH spend on btcd for RV64

  A caller runs NewEngine and then Execute. This record lists what the proof
  assumes about the arguments, the linked code, the Go runtime and the hash and
  signature packages. The caller passes the cached hashes of the transaction,
  no signature cache and a nil fetcher. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (base)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Handlers Inner Services Tools VerifyCode checkArea)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized entry)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- NewEngine returned the engine `vm` for the witness program at the end of
the locking script. -/
def ReturnedProgram (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (r : Nat → Word) (m : Memory) (script cap : Word) (n : Nat)
    (t : State) : Prop :=
  ∃ before, ViaStacks p live respond old vm pair main alt r m before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
    Built p live old vm pair m r script cap main alt 0 (r 10 + 2) (word n) (r 12 + -2) t

/-- The premises of a call of NewEngine and Execute for a witness program of
version zero. The opcode `op` pushes the program, the witness has `items` items,
and Execute takes at most `cost` from the heap. The set
`live` is what the runtime protects during NewEngine, and `I` the part of it
that Execute needs. The witness headers are at `wit`. -/
structure ProgramEntry (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (S V E : Service) (depth e fee e' fee' k v : Nat) (op : UInt8)
    (items cost : Nat) (m : Memory)
    (r : Nat → Word) (old ra wit wcap : Word) {i count : Nat}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (digest : List UInt8) (flags : Script.Flags) (ctx : SpendContext) : Prop where
  /-- The stack pointer of the caller. -/
  top : r 2 = old + 200
  /-- The return links are even. -/
  even : r 1 &&& ~~~1 = r 1 ∧ ra &&& ~~~1 = ra
  /-- The flags argument holds the consensus flags. -/
  mask : (r 15).truncate 32 = Spend.btcdFlagWord flags
  /-- The P2SH rule and the witness rule are on. -/
  rules : flags.p2sh = true ∧ flags.witness = true
  /-- There is no signature cache and no fetcher, but a hash cache. -/
  caches : r 16 = 0 ∧ r 17 ≠ 0 ∧ r 9 = 0
  /-- The locking script exists, and its length. -/
  size : r 10 ≠ 0 ∧ r 11 = word (0 :: op :: digest).length
  /-- The opcode pushes the program. -/
  hash : digest.length = op.toNat
  /-- A witness program has 2 to 40 bytes. -/
  range : 2 ≤ op.toNat ∧ op.toNat ≤ 40
  /-- The unlocking script is empty. -/
  unlockAt : ParseInput p live m old (r 27) at_.script at_.cap []
  /-- The locking script. -/
  lockAt : ParseInput p live m old (r 27) (r 10) (r 12) (0 :: op :: digest)
  /-- The linked code of the constructor, and the frame of the wrapper. -/
  setup : Setup p live old m
  /-- The tokenizer and its tables. -/
  parser : ParserImage p live m old (r 27)
  /-- The code that recognizes a witness program. -/
  builder : BuildWitness.NativeImage p live m old
  /-- The code that looks up the spent output. -/
  lookup : Loaded live old m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
    (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
  /-- The stack bound of the goroutine. -/
  guard : DataAccess p.readable (r 27 + 16) 8 ∧ (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat
  /-- The type of the stack slots. -/
  stack : StackSetup p live old m
  /-- The live bytes lie outside all frames. -/
  free : StackClear live old
  /-- The transaction argument of the constructor. -/
  source : Transaction p live old (r 13)
  /-- The constructor sees the witness. -/
  observed : at_.WitnessFields live items
  /-- The runtime allocates the engine and the pair of script slices. -/
  objects : NewEngine.Objects p live respond old r m
  /-- Both lie outside all frames. -/
  apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
    NewEngine.Clear old vm 440 ∧ NewEngine.Clear old pair 48
  /-- The runtime allocates both stacks. -/
  allocations : StackAllocations p live respond old r m
  /-- The inputs of Execute are live and outside the frame of NewEngine. -/
  inputs : ∀ x, I x → live x ∧ 296 ≤ (x - old).toNat
  /-- The locking script is an input, and it can be read. -/
  script : Span I (r 10) (0 :: op :: digest).length ∧
    Span p.readable (r 10) (0 :: op :: digest).length
  /-- The transaction is an input. -/
  spans : Spans (OpCheckSig.Far p I old) m (r 13)
  /-- Its parts are aligned. -/
  aligned : Aligned m (r 13)
  /-- Its scripts fit their capacities. -/
  sized : Sized m (r 13)
  /-- It is the transaction of the spend. -/
  body : Spend.TxRead.body m (r 13) = ctx.tx.body
  /-- The witness of the checked input. -/
  held : readLE m (entry m (r 13 + 8) i + word 64) 8 = wit ∧
    readLE m (entry m (r 13 + 8) i + word 72) 8 = word items ∧
    readLE m (entry m (r 13 + 8) i + word 80) 8 = wcap
  /-- The headers of the items. -/
  witness : Span I wit (24 * items) ∧ Span p.readable wit (24 * items) ∧ wit.toNat % 8 = 0
  /-- The cached hashes of the transaction. -/
  hashes : CachedHashes (fun x => p.readable x ∧ I x) m (r 17) ctx.tx.body
  /-- The amount of the spent output. -/
  amount : UInt64.ofBitVec (r 8) = ctx.amount
  /-- The code between the scripts. -/
  tools : Tools p I m
  /-- The code of OP_HASH160 and OP_EQUAL. -/
  handlers : Handlers p I m
  /-- The code of OP_EQUALVERIFY. -/
  verify : VerifyCode p I m
  /-- The code of OP_DUP. -/
  dup : Linked p I m (btcdRV64DupNBase, btcdRV64DupN)
  /-- The code and the services of verifyWitnessProgram. -/
  program : VerifyTools p (Responds respond) H I m v
  /-- The code and the services of the segwit verifier. -/
  serves : OpCheckSig.WitnessTools p (Responds respond) H V (fun x => p.readable x ∧ I x) e' fee' m
  /-- The code and data of OP_CHECKSIG. -/
  images : OpCheckSig.Images p I old S V E (checkArea old depth) (r 27) m
  /-- The stack depths of OP_CHECKSIG. -/
  depths : OpCheckSig.Depths p H S V E (checkArea old depth)
  /-- The stack area covers the deepest calls. -/
  deep : 2008 + e' ≤ depth ∧ 288 + e ≤ depth ∧ 344 + k ≤ depth ∧ 528 + v ≤ depth
  /-- The Go runtime, Hash160, the hash functions and the secp256k1 package. -/
  services : Services p (Responds respond) H S V E e fee e' fee' k
  /-- The runtime joins strings. -/
  concats : Concats p (Responds respond) H
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ vm pair main alt s, ReturnedProgram p live respond old vm pair main alt r m at_.script
      at_.cap digest.length s →
    Execute.World p H (fun x => I x ∨ Inner pair 48 x) s.mem old (r 27) vm pair main depth ∧
      cost ≤ H.room s.mem ∧ writerAssert.Cached p H s.mem

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
