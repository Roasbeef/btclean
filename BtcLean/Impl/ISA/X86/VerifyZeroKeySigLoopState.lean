import BtcLean.Impl.ISA.X86.VerifyZeroKeyPopMatch
import BtcLean.Impl.ISA.X86.VerifyUnlockSigReads
import BtcLean.Impl.ISA.X86.VerifyUnlockSigLoop

/-!
  # The locking loop before the last P2PKH opcode

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The loop includes the signature, null key and pending signature
    opcode.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The incremented state has the original two entries and a reader
with zero current length and twenty bytes of capacity. -/
structure ZeroKeySigLoop (hash : List UInt8) (array : Word) (items : Items)
    (checked t : State) : Prop where
  /-- The comparison finished on the ordinary path. -/
  trace : CheckedTrace permissions checked t
  /-- The linked token reader caller is next. -/
  pc : t.pc = coreAMD64EvalScriptBase + 490
  /-- The increment is the only write. -/
  mem : t.mem = Eval.increment checked.mem sp
  /-- The thread segment is unchanged. -/
  tls : t.fsBase = 0x6000
  /-- The interpreter's active registers are intact. -/
  regs : Eval.Live sp (registers 6) t.regs
  /-- The interpreter image remains present. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript t.mem
  /-- The original locking input remains present. -/
  source : Source hash t.mem
  /-- The word references and control flags survived. -/
  fields : SigFields t.mem
  /-- The operation count is unchanged. -/
  ops : (readLE t.mem (sp + 100#64) 4).truncate 32 = 3
  /-- The byte cursor identifies the last script byte. -/
  iter : readLE t.mem (sp + 184#64) 8 = data + 24
  /-- The remaining byte is OP_CHECKSIG. -/
  rest : Core.ScriptRange t.mem (data + 24) (data + 25) [172]
  /-- The temporary vector is still empty. -/
  header : Core.Output.Header t.mem (sp + 288#64) (reader 20) (reader 20) (reader 20 + 20)
  /-- The two original entries still occupy the first two slots. -/
  stack : ItemStack permissions live t.mem sp array 4 items
  /-- The retained temporary allocation is separate from every live allocation. -/
  space : DataAllocation (Eval.Payload.Sequence.occupied live array 4 items) permissions (reader
    20) 20

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
