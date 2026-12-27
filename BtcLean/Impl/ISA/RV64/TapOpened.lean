import BtcLean.Impl.ISA.RV64.KeyPathTurned
import BtcLean.Impl.ISA.RV64.ScriptHashFirst
import BtcLean.Impl.ISA.RV64.ScriptHashLock
import BtcLean.Impl.ISA.RV64.SmallNumberStep
import BtcLean.Impl.ISA.RV64.SteadyCache

/-!
  # The state in which Execute gets a Taproot spend on RV64

  Checked claims:
  * The record names the premises that a key spend and a script path share: the
    engine that NewEngine made for a locking script OP_1 and a key of 32 bytes,
    the code between the scripts, and the headers of the witness.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Tools)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine is ready for a Taproot spend. The locking script is at `data`, and
the headers of the `n` items of the witness are at `wit`. -/
structure TapOpened (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (m : Memory)
    (old g vm pair main data cap wit : Word) (depth n : Nat) (key : List UInt8) : Prop where
  /-- The area covers the calls between the scripts. -/
  room : 1080 ≤ depth
  /-- The premises of the loop. -/
  world : World p H I m old g vm pair main depth
  /-- The two objects are aligned. -/
  aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0
  /-- The two objects are separate. -/
  apart : DisjointRead main (24 * 1003) vm 440
  /-- The code between the scripts. -/
  tools : Tools p I m
  /-- The code of OP_1. -/
  push : PushCode ⟨p, H, g, I, m, vm, main, 1003⟩ lib
  /-- verifyWitnessProgram. -/
  program : Linked p I m (verify, btcdRV64VerifyWitnessProgram)
  /-- The locking script. -/
  locking : ParseInput p I m old g data cap (0x51 :: 0x20 :: key)
  /-- The key has 32 bytes. -/
  size : key.length = 32
  /-- The key is true as a number. -/
  yes : Script.castToBool key = true
  /-- The engine is at the locking script. -/
  fields : PushFields m vm 1
  /-- The main stack is empty. -/
  header : NewEngine.SliceAt m (vm + 288) main (word 0) 1003
  /-- The script version is zero. -/
  plain : readLE m (vm + 80) 2 = 0
  /-- There is no debug callback. -/
  callback : readLE m (vm + 432) 8 = 0
  /-- The input is not marked as P2SH. -/
  unmarked : readLE m (vm + word 82) 1 = 0
  /-- The tokenizer is at the start of the locking script. -/
  fresh : Scan.Fresh m (vm + 176) data (word (0x51 :: 0x20 :: key).length) cap
  /-- The opcode index and the opcode count are zero. -/
  counters : readLE m (vm + 160) 8 = 0 ∧ readLE m (vm + 376) 8 = 0
  /-- The engine has the witness program. -/
  found : readLE m (vm + word 392) 8 ≠ 0 ∧ readLE m (vm + word 400) 8 = 32
  /-- Its version is one. -/
  version : readLE m (vm + word 384) 8 = 1
  /-- The Taproot rules are active. -/
  active : readLE m (vm + word 0) 4 &&& 65536 ≠ 0
  /-- The headers of the witness items can be read. -/
  rows : Span (fun x => p.readable x ∧ I x) wit (24 * n)
  /-- They are aligned. -/
  rowsAligned : wit.toNat % 8 = 0
  /-- The cache of type assertions is valid. -/
  cached : writerAssert.Cached p H m
  /-- The services keep the cache valid. -/
  steady : SteadyCache p lib H
  /-- The library serves the allocations of the runtime. -/
  boxes : Boxes p lib H

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
