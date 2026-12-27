import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.RV64.OpCheckSigDepths
import BtcLean.Impl.ISA.RV64.OpCheckSigImages
import BtcLean.Impl.ISA.RV64.ProgramTools
import BtcLean.Impl.ISA.RV64.ScriptHashAdvance
import BtcLean.Impl.ISA.RV64.ScriptHashShared
import BtcLean.Impl.ISA.RV64.ScriptHashSignInputs
import BtcLean.Impl.ISA.RV64.ScriptHashTools
import BtcLean.Impl.ISA.RV64.ScriptHashVerify
import BtcLean.Impl.ISA.RV64.WitnessTools

/-!
  # The engine for a witness spend on RV64

  This record holds the premises of Execute on the engine that NewEngine
  returns for an empty unlocking script, a version-zero program and a witness
  with `items` items. The opcode `op` pushes the program. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Handlers SignInputs Tools VerifyCode checkArea)
open BtcLean.Impl.ISA.Spend.TxRead (entry)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The constructor returned the engine `vm` in the memory `m`. The locking
script is at `data`, the bytes of the program are also at `prog`, and the
witness headers are at `wit`. -/
structure ProgramOpened (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (S V E : Service) (m : Memory)
    (old g vm pair main data cap prog room wit wcap txs : Word)
    (depth e e' fee' k v : Nat) (op : UInt8) (items : Nat) (digest : List UInt8)
      (flags : Script.Flags)
    (ctx : SpendContext) : Prop where
  /-- The premises of the loop. -/
  world : World p H I m old g vm pair main depth
  /-- The area covers the deepest call of each step. -/
  deep : 2008 + e' ≤ depth ∧ 288 + e ≤ depth ∧ 344 + k ≤ depth ∧ 528 + v ≤ depth
  /-- The two objects are aligned. -/
  aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0
  /-- The two objects are separate. -/
  apart : DisjointRead main (24 * 1003) vm 440
  /-- The code between the scripts. -/
  tools : Tools p I m
  /-- The code of OP_HASH160 and OP_EQUAL. -/
  handlers : Handlers p I m
  /-- The code of OP_EQUALVERIFY. -/
  verify : VerifyCode p I m
  /-- The code of OP_DUP. -/
  dup : Linked p I m (btcdRV64DupNBase, btcdRV64DupN)
  /-- The code and the services of verifyWitnessProgram. -/
  program : VerifyTools p lib H I m v
  /-- The code and the services of the segwit verifier. -/
  serves : OpCheckSig.WitnessTools p lib H V (fun x => p.readable x ∧ I x) e' fee' m
  /-- The code and data of OP_CHECKSIG. -/
  images : OpCheckSig.Images p H I old S V E (checkArea old depth) g m
  /-- Its stack depths. -/
  depths : OpCheckSig.Depths p H S V E (checkArea old depth)
  /-- The locking script. -/
  locking : ParseInput p I m old g data cap (0 :: op :: digest)
  /-- The opcode pushes the program. -/
  hash : digest.length = op.toNat
  /-- The engine is at the locking script, with an empty alternate stack. -/
  fields : PushFields m vm 1
  /-- The main stack is empty. -/
  header : NewEngine.SliceAt m (vm + 288) main (word 0) 1003
  /-- The script version is zero. -/
  version : readLE m (vm + word 80) 2 = 0
  /-- There is no debug callback. -/
  callback : readLE m (vm + 432) 8 = 0
  /-- The input is not marked as P2SH. -/
  unmarked : readLE m (vm + word 82) 1 = 0
  /-- CLEANSTACK is off. -/
  clean : readLE m (vm + word 0) 4 &&& 32 = 0
  /-- The tokenizer is at the start of the locking script. -/
  fresh : Scan.Fresh m (vm + 176) data (word (0 :: op :: digest).length) cap
  /-- The opcode index and the opcode count are zero. -/
  counters : readLE m (vm + 160) 8 = 0 ∧ readLE m (vm + 376) 8 = 0
  /-- The script list and its capacity. -/
  listed : readLE m (vm + word 128) 8 = pair ∧ readLE m (vm + word 144) 8 = 2
  /-- The list can be read. -/
  list : Span I pair 48 ∧ Span p.readable pair 48
  /-- The engine has the witness program. The version is in `inputs`. -/
  found : readLE m (vm + word 392) 8 = prog ∧ readLE m (vm + word 400) 8 = word op.toNat ∧
    readLE m (vm + word 408) 8 = room
  /-- The program can be read. -/
  source : Span I prog op.toNat ∧ Span p.readable prog op.toNat ∧ Stored prog digest m
  /-- The witness of the checked input. -/
  held : readLE m (entry m (txs + 8) ctx.index + word 64) 8 = wit ∧
    readLE m (entry m (txs + 8) ctx.index + word 72) 8 = word items ∧
    readLE m (entry m (txs + 8) ctx.index + word 80) 8 = wcap
  /-- The headers of the items. -/
  witness : Span I wit (24 * items) ∧ Span p.readable wit (24 * items) ∧ wit.toNat % 8 = 0
  /-- The fields that OP_CHECKSIG reads, and the transaction. -/
  inputs : SignInputs p V I old vm txs flags ctx m m true
  /-- The cached hashes of the transaction. -/
  hashes : CachedHashes (fun x => p.readable x ∧ I x) m (readLE m (vm + word 96) 8) ctx.tx.body
  /-- The amount of the spent output. -/
  amount : UInt64.ofBitVec (readLE m (vm + word 416) 8) = ctx.amount
  /-- The cache of type assertions is valid. -/
  cached : writerAssert.Cached p H m

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
