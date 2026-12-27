import BtcLean.Impl.ISA.RV64.ScriptHashHandlers
import BtcLean.Impl.ISA.RV64.ScriptHashRedeemRun
import BtcLean.Impl.ISA.RV64.ScriptHashShared
import BtcLean.Impl.ISA.RV64.ScriptHashSignInputs
import BtcLean.Impl.ISA.RV64.ScriptHashTools

/-!
  # The memory at the entry of Execute for a P2SH spend on RV64

  This record contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word record)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The constructor returned the engine `vm` in the memory `m`. The unlocking
script is at `sdata` and the locking script at `data`. -/
structure Opened (p : Permissions) (H : GoHeap) (I : Word → Prop) (S V E : Service) (m : Memory)
    (old g vm pair main sdata scap data cap txs : Word) (depth e e' k : Nat)
    (sig digest : List UInt8) (flags : Script.Flags) (ctx : SpendContext) : Prop where
  /-- The premises of the loop. -/
  world : World p H I m old g vm pair main depth
  /-- The area covers the deepest calls of OP_HASH160 and OP_EQUAL. -/
  deep : 432 ≤ depth ∧ 288 + e ≤ depth ∧ 296 + k ≤ depth
  /-- The area covers the deepest call of OP_CHECKSIG. -/
  room : 1232 + e' ≤ depth
  /-- The two objects are aligned. -/
  aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0
  /-- The two objects are separate. -/
  apart : DisjointRead main (24 * 1003) vm 440
  /-- The code between the scripts. -/
  tools : Tools p I m
  /-- The code of OP_HASH160 and OP_EQUAL. -/
  handlers : Handlers p I m
  /-- The code and data of OP_CHECKSIG. -/
  images : OpCheckSig.Images p H I old S V E (checkArea old depth) g m
  /-- Its stack depths. -/
  depths : OpCheckSig.Depths p H S V E (checkArea old depth)
  /-- The opcode tables. -/
  opcodes : Tables p I sdata sig m
  /-- The records of all opcodes can be read. -/
  table : ∀ op, DataAccess p.readable (record btcdRV64OpcodesBase op + 24) 8
  /-- The unlocking script. -/
  unlocking : ParseInput p I m old g sdata scap sig
  /-- The locking script. -/
  locking : ParseInput p I m old g data cap ([0xa9, 0x14] ++ digest ++ [0x87])
  /-- The hash has 20 bytes. -/
  hash : digest.length = 20
  /-- The unlocking script is within the size limit. -/
  short : sig.length ≤ 10000
  /-- The engine is at its first script, with an empty alternate stack. -/
  fields : PushFields m vm 0
  /-- The main stack is empty. -/
  header : NewEngine.SliceAt m (vm + 288) main (word 0) 1003
  /-- The script version is zero. -/
  version : readLE m (vm + 80) 2 = 0
  /-- There is no debug callback. -/
  callback : readLE m (vm + 432) 8 = 0
  /-- The constructor marked the input as P2SH. -/
  marked : readLE m (vm + 82) 1 = 1
  /-- CLEANSTACK is off. -/
  clean : readLE m (vm + word 0) 4 &&& 32 = 0
  /-- The tokenizer is at the start of the unlocking script. -/
  fresh : Scan.Fresh m (vm + 176) sdata (word sig.length) scap
  /-- The opcode index and the opcode count are zero. -/
  counters : readLE m (vm + 160) 8 = 0 ∧ readLE m (vm + 376) 8 = 0
  /-- The script list and its capacity. -/
  listed : readLE m (vm + 128) 8 = pair ∧ readLE m (vm + 144) 8 = 2
  /-- The list can be read and is aligned. -/
  list : Span I pair 48 ∧ Span p.readable pair 48 ∧ pair.toNat % 8 = 0
  /-- Its second entry is the locking script. -/
  entry : NewEngine.SliceAt m (pair + 24) data (word ([0xa9, 0x14] ++ digest ++ [0x87]).length) cap
  /-- The fields that OP_CHECKSIG reads, and the transaction. -/
  inputs : SignInputs p V I old vm txs flags ctx m m

end BtcLean.Impl.ISA.RV64.ScriptHash
