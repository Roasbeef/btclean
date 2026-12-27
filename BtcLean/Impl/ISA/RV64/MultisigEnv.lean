import BtcLean.Impl.ISA.MultisigMode
import BtcLean.Impl.ISA.RV64.HashService
import BtcLean.Impl.ISA.RV64.MultisigBase
import BtcLean.Impl.ISA.RV64.RecordCursorFits
import BtcLean.Impl.ISA.RV64.SigCacheAllowed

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
open BtcLean.Impl.ISA.Multisig (Call Item Mode Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word LiveTables)

/-- The inputs of the opcode, with their values at its first instruction. -/
structure Env (p : Permissions) (S V : Service) (I : Word → Prop) (c : Call)
    (cur : SigParse.Cursor) (index : Nat) (flags : Script.Flags) (script : List UInt8)
    (start : Memory) : Prop extends Base p I c start where
  /-- The script flags. -/
  flags : readLE start c.vm 4 = Spend.flagWord flags
  /-- The script is a legacy script or belongs to a version-zero witness
  program. -/
  mode : Mode c start
  /-- The signature cache is one that the check allows. -/
  cache : SigCache.Allowed p V.allows I start (readLE start (c.vm + 88) 8)
  /-- The signed input. -/
  index : readLE start (c.vm + 72) 8 = word index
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
  /-- The opcode does not write the flag of the barrier. -/
  clear : DisjointRead c.vm 440 btcdRV64Barrier 4 ∧
    DisjointRead (StackPush.slot c.main c.below) 24 btcdRV64Barrier 4
  /-- The lowest slot lies outside the code of the opcode. -/
  outside : DisjointRead (StackPush.slot c.main c.below) 24 btcdRV64OpCheckMultiSigBase
    btcdRV64OpCheckMultiSig.size
  /-- The code and constants of the hash call and of the secp256k1 package. -/
  images : (∀ x, S.image x → Seen p I x ∧ start x = S.bytes x) ∧
    ∀ x, V.image x → Seen p I x ∧ start x = V.bytes x
  /-- The slots of the operands on the main stack. -/
  rows : ∀ i x, c.items[i]? = some x →
    Span (Seen p I) (StackPush.slot c.main (c.below + i)) 24 ∧
      SliceAt start (StackPush.slot c.main (c.below + i)) x.ptr (word x.bytes.length) (word x.cap)
  /-- The operands. -/
  items : ∀ x ∈ c.items, x.At p I start
  /-- The lowest slot can be written. -/
  target : Span p.writable (StackPush.slot c.main c.below) 24

end BtcLean.Impl.ISA.RV64.Multisig
