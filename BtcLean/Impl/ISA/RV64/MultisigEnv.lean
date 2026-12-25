import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.RV64.BaseVerifyCall
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.HashService
import BtcLean.Impl.ISA.RV64.ParsePlace
import BtcLean.Impl.ISA.RV64.RecordCursorFits
import BtcLean.Impl.ISA.StackPush

/-!
  # The inputs of btcd's RV64 opcodeCheckMultiSig

  The opcode and its callees read the operands, the script, the transaction
  inside the engine, the opcode tables and the linked code. These bytes stay
  the same during the whole call. The opcode writes two words of the engine,
  the depth of the main stack and the number of operations, and no input
  contains them.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word LiveTables)

/-- All linked code that the opcode runs, up to the library calls. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64OpCheckMultiSigBase, btcdRV64OpCheckMultiSig),
    (btcdRV64StackPopIntBase, btcdRV64StackPopInt), (btcdRV64NipNBase, btcdRV64NipN),
    (btcdRV64MakeScriptNumBase, btcdRV64MakeScriptNum)] ++ SigParse.texts ++ BaseVerify.texts

/-- The type descriptors and the constants that the opcode names. -/
def datas : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType),
    (btcdRV64ParsedSigPointerTypeBase, btcdRV64ParsedSigPointerType),
    (btcdRV64ParsedSigTypeBase, btcdRV64ParsedSigType),
    (btcdRV64TrueTypeBase, btcdRV64TrueType)] ++ SigParse.data ++ Legacy.types

/-- The two words of the engine that the opcode writes. -/
def gaps (vm : Word) : List (Word × Nat) := [(vm + 296, 8), (vm + 376, 8)]

/-- The inputs of the opcode, with their values at its first instruction. The
script is a legacy script, and the signature cache is off. -/
structure Env (p : Permissions) (S V : Service) (I : Word → Prop) (c : Call)
    (cur : SigParse.Cursor) (index : Nat) (flags : Script.Flags) (script : List UInt8)
    (start : Memory) : Prop where
  /-- The engine can be read and written, and it is aligned. -/
  engine : Span p.readable c.vm 440 ∧ Span p.writable c.vm 440 ∧ c.vm.toNat % 8 = 0
  /-- The other words of the engine are inputs. -/
  fixed : Span I c.vm 296 ∧ Span I (c.vm + 304) 72 ∧ Span I (c.vm + 384) 56
  /-- No input lies in the two written words. -/
  gap : ∀ x, I x → Outside (gaps c.vm) x
  /-- The script flags. -/
  flags : readLE start c.vm 4 = Spend.flagWord flags
  /-- Numbers need not have their minimal encoding. -/
  lax : readLE start (c.vm + 312) 1 = 0
  /-- There is no witness program and no Taproot context. -/
  legacy : readLE start (c.vm + 392) 8 = 0 ∧ readLE start (c.vm + 424) 8 = 0
  /-- The signature cache is nil. -/
  cache : readLE start (c.vm + 88) 8 = 0
  /-- The signed input. -/
  index : readLE start (c.vm + 72) 8 = word index
  /-- The array and the capacity of the main stack. -/
  header : readLE start (c.vm + 288) 8 = c.main ∧ readLE start (c.vm + 304) 8 = word 1003
  /-- The scripts of the engine. -/
  scripts : readLE start (c.vm + 128) 8 = cur.table ∧
    readLE start (c.vm + 136) 8 = word cur.count
  /-- The current script and the last separator. -/
  place : readLE start (c.vm + 152) 8 = word cur.index ∧
    readLE start (c.vm + 168) 8 = word cur.sep
  /-- The slice record of the current script. -/
  record : Span (Seen p I) cur.record 24 ∧ readLE start cur.record 8 = cur.text ∧
    readLE start (cur.record + 8) 8 = word script.length ∧
    readLE start (cur.record + 16) 8 = word cur.cap
  /-- The bytes of the script. -/
  code : Span (Seen p I) cur.text script.length ∧ Deletion.Stored cur.text script start
  /-- The transaction inside the engine. -/
  tx : Spans (Seen p I) start (c.vm + 8)
  /-- Its parts are aligned. -/
  lined : Aligned start (c.vm + 8)
  /-- Its scripts fit their capacities, and it is shorter than 1 GiB. -/
  sized : Sized start (c.vm + 8)
  /-- The pointer to the opcode table. -/
  slot : Span (Seen p I) btcdRV64Slot 8
  /-- The opcode table. -/
  records : Span (Seen p I) btcdRV64OpcodesBase (256 * 32)
  /-- The table of success opcodes. -/
  hits : Span (Seen p I) btcdRV64SuccessBase 256
  /-- The opcode tables hold their initial values. -/
  tables : LiveTables start btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The processor flag selects the scalar comparison. -/
  scalar : Seen p I vectorFlag ∧ start vectorFlag = 0
  /-- The write barrier is off. -/
  barrier : Span (Seen p I) btcdRV64Barrier 4 ∧ readLE start btcdRV64Barrier 4 = 0
  /-- The opcode does not write the flag of the barrier. -/
  clear : DisjointRead c.vm 440 btcdRV64Barrier 4 ∧
    DisjointRead (StackPush.slot c.main c.below) 24 btcdRV64Barrier 4
  /-- The lowest slot lies outside the code of the opcode. -/
  outside : DisjointRead (StackPush.slot c.main c.below) 24 btcdRV64OpCheckMultiSigBase
    btcdRV64OpCheckMultiSig.size
  /-- The type descriptors and constants. -/
  data : ∀ t ∈ datas, Constant p I start t
  /-- The code. -/
  text : ∀ t ∈ texts, Linked p I start t
  /-- The code and constants of the hash call and of the secp256k1 package. -/
  images : (∀ x, S.image x → Seen p I x ∧ start x = S.bytes x) ∧
    ∀ x, V.image x → Seen p I x ∧ start x = V.bytes x
  /-- The slots of the operands on the main stack. -/
  rows : ∀ i x, c.items[i]? = some x →
    Span (Seen p I) (StackPush.slot c.main (c.below + i)) 24 ∧
      (StackPush.slot c.main (c.below + i)).toNat % 8 = 0 ∧
      SliceAt start (StackPush.slot c.main (c.below + i)) x.ptr (word x.bytes.length) (word x.cap)
  /-- The operands. -/
  items : ∀ x ∈ c.items, x.At p I start
  /-- The lowest slot can be written. -/
  target : Span p.writable (StackPush.slot c.main c.below) 24

end BtcLean.Impl.ISA.RV64.Multisig
