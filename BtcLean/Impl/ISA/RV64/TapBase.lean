import BtcLean.Impl.ISA.RV64.ProgramBuilt
import BtcLean.Impl.ISA.RV64.Responds
import BtcLean.Impl.ISA.RV64.TapOpened

/-!
  # The common premises of a Taproot spend on btcd for RV64

  A caller runs NewEngine and then Execute. This record lists what the proof
  assumes about the arguments, the linked code and the Go runtime for a key
  spend and for a script path. The caller passes the cached hashes of the
  transaction. It may pass a fetcher for spent outputs.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Tools)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The premises of a call of NewEngine and Execute for a Taproot spend whose
witness has `n` items.
The set `live` is what the runtime protects during NewEngine, and `I` the part
of it that Execute needs. -/
structure TapBase (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (depth n : Nat) (m : Memory) (r : Nat → Word) (old ra wit : Word)
    {i count : Nat} (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (flags : Script.Flags) (key : List UInt8) : Prop where
  /-- The area covers the calls between the scripts. -/
  room : 1080 ≤ depth
  /-- The stack pointer of the caller. -/
  top : r 2 = old + 200
  /-- The return links are even. -/
  even : r 1 &&& ~~~1 = r 1 ∧ ra &&& ~~~1 = ra
  /-- The flags argument holds the consensus flags. -/
  mask : (r 15).truncate 32 = Spend.btcdFlagWord flags
  /-- The P2SH rule, the witness rule and the Taproot rule are on. -/
  rules : flags.p2sh = true ∧ flags.witness = true ∧ flags.taproot = true
  /-- There is a hash cache. -/
  cache : r 17 ≠ 0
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
  observed : at_.WitnessFields live n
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
  /-- The headers of the witness items. -/
  rows : Span (fun x => p.readable x ∧ I x) wit (24 * n)
  /-- They are aligned. -/
  rowsAligned : wit.toNat % 8 = 0
  /-- The code between the scripts. -/
  tools : Tools p I m
  /-- The code of OP_1. -/
  push : PushCode ⟨p, H, r 27, I, m, 0, 0, 1003⟩ (Responds respond)
  /-- verifyWitnessProgram. -/
  program : Linked p I m (verify, btcdRV64VerifyWitnessProgram)
  /-- The services keep the cache of type assertions valid. -/
  steady : SteadyCache p (Responds respond) H
  /-- The library serves the allocations of the runtime. -/
  boxes : Boxes p (Responds respond) H

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
