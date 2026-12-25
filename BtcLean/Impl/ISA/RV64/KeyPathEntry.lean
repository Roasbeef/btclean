import BtcLean.Impl.ISA.RV64.KeyPathOpened
import BtcLean.Impl.ISA.RV64.ProgramBuilt
import BtcLean.Impl.ISA.RV64.Responds
import BtcLean.Impl.ISA.Spend.TaprootKeyRule

/-!
  # The premises of a Taproot key spend on btcd for RV64

  A caller runs NewEngine and then Execute. This record lists what the proof
  assumes about the arguments, the linked code, the Go runtime, the hash
  functions and the BIP340 package. The caller passes the cached hashes of the
  transaction, no signature cache and a nil fetcher.

  A nil fetcher leaves the engine without the spent output, which btcd reads
  for a hash type with ANYONECANPAY. The field `args` therefore has no instance
  for such a signature.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner Tools)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools KeySpend spend)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (Built verify)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

/-- NewEngine returned the engine `vm` for the Taproot output with the locking
script at `r 10`. -/
def ReturnedKey (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (r : Nat → Word) (m : Memory) (script cap : Word)
    (t : State) : Prop :=
  ∃ before, ViaStacks p live respond old vm pair main alt r m before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
    Built p live old vm pair m r script cap main alt 1 (r 10 + 2) (word 32) (r 12 + -2) t

/-- The arguments of verifyTaprootKeySpend, from the arguments of NewEngine and
the headers of the witness at `wit`. -/
def asked (m : Memory) (r : Nat → Word) (wit : Word) : Nat → Word
  | 10 => r 10 + 2
  | 11 => word 32
  | 12 => r 12 + -2
  | 13 => readLE m wit 8
  | 14 => readLE m (wit + 8) 8
  | 15 => readLE m (wit + 16) 8
  | 16 => r 13
  | 17 => r 14
  | 19 => r 17
  | 20 => r 16
  | _ => 0

/-- The premises of a call of NewEngine and Execute for a Taproot key spend.
The set `live` is what the runtime protects during NewEngine, and `I` the part
of it that Execute needs. -/
structure KeyEntry (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (depth below e fee most : Nat) (m : Memory) (r : Nat → Word)
    (old ra wit : Word) {i count : Nat}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (flags : Script.Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (key sig : List UInt8) : Prop where
  /-- The stack pointer of the caller. -/
  top : r 2 = old + 200
  /-- The return links are even. -/
  even : r 1 &&& ~~~1 = r 1 ∧ ra &&& ~~~1 = ra
  /-- The flags argument holds the consensus flags. -/
  mask : (r 15).truncate 32 = Spend.btcdFlagWord flags
  /-- The P2SH rule, the witness rule and the Taproot rule are on. -/
  rules : flags.p2sh = true ∧ flags.witness = true ∧ flags.taproot = true
  /-- There is a hash cache and no fetcher. -/
  caches : r 17 ≠ 0 ∧ r 9 = 0
  /-- The locking script is not at address zero, and its length is passed. -/
  length : r 10 ≠ 0 ∧ r 11 = word (0x51 :: 0x20 :: key).length
  /-- The key has 32 bytes. -/
  size : key.length = 32
  /-- The key is true as a stack element. -/
  yes : Script.castToBool key = true
  /-- The unlocking script is empty. -/
  unlockAt : ParseInput p live m old (r 27) at_.script at_.cap []
  /-- The locking script. -/
  lockAt : ParseInput p live m old (r 27) (r 10) (r 12) (0x51 :: 0x20 :: key)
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
  /-- The bound itself is an input. -/
  bound : Span I (r 27 + 16) 8
  /-- The type of the stack slots. -/
  stack : StackSetup p live old m
  /-- The live bytes lie outside all frames. -/
  free : StackClear live old
  /-- The transaction argument of the constructor. -/
  source : Transaction p live old (r 13)
  /-- The constructor sees the witness. -/
  observed : at_.WitnessFields live witness.length
  /-- The runtime allocates the engine and the pair of script slices. -/
  objects : NewEngine.Objects p live respond old r m
  /-- Both lie outside all frames. -/
  apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
    NewEngine.Clear old vm 440 ∧ NewEngine.Clear old pair 48
  /-- The runtime allocates both stacks. -/
  allocations : StackAllocations p live respond old r m
  /-- The inputs of Execute are live and outside the frame of NewEngine. -/
  inputs : ∀ x, I x → live x ∧ 296 ≤ (x - old).toNat
  /-- The locking script is an input. -/
  script : Span I (r 10) (0x51 :: 0x20 :: key).length
  /-- The arguments of the key spend, among them the transaction. -/
  args : KeySpend p I m (asked m r wit) ctx witness key sig most
  /-- The witness belongs to the checked input. -/
  table : readLE m (TxRead.entry m (r 13 + 8) ctx.index + 64) 8 = wit
  /-- The headers of the witness items. -/
  rows : Span (fun x => p.readable x ∧ I x) wit (24 * witness.length)
  /-- They are aligned. -/
  rowsAligned : wit.toNat % 8 = 0
  /-- The witness has a signature and at most one annex. -/
  shape : KeyWitness witness sig
  /-- The code between the scripts. -/
  tools : Tools p I m
  /-- The code of OP_1. -/
  push : PushCode ⟨p, H, r 27, I, m, 0, 0⟩ (Responds respond)
  /-- verifyWitnessProgram. -/
  program : Linked p I m (verify, btcdRV64VerifyWitnessProgram)
  /-- verifyTaprootKeySpend. -/
  spends : Linked p I m (spend, btcdRV64VerifyTaprootKeySpend)
  /-- The code and the services of the signature check. -/
  build : BuildTools p (Responds respond) H below I m e fee most
  /-- The stack area covers the deepest calls. -/
  deep : 8 ≤ e ∧ e + 1072 ≤ depth
  /-- The services keep the cache of type assertions valid. -/
  steady : SteadyCache p (Responds respond) H
  /-- The library serves the allocations of the runtime. -/
  boxes : Boxes p (Responds respond) H
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ vm pair main alt s, ReturnedKey p live respond old vm pair main alt r m at_.script
      at_.cap s →
    Execute.World p H (fun x => I x ∨ Inner pair 48 x) s.mem old (r 27) vm pair main depth ∧
      H.charge 9 + H.charge 24 + keyCost H fee (annex? witness) ≤ H.room s.mem ∧
      writerAssert.Cached p H s.mem

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
