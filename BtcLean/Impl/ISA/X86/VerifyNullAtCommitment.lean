import BtcLean.Impl.ISA.X86.VerifyNullLiteralAdvance
import BtcLean.Impl.ISA.X86.VerifyUnlockCommitment

/-!
  # The null-signature stack before the literal

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * The loop state retains the three slots and the remaining P2PKH script.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {loop : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two charged handlers have finished. The next interpreter
iteration sees the commitment, equality check and signature check. -/
structure NullAtCommitment (hash key : List UInt8) (array fresh : Word)
    (ended loop : State) : Prop where
  /-- The checked loop advanced from the completed HASH160. -/
  path : NullLooped hash (data + 2) ended loop
  /-- The old array holds the signature, key and computed digest. -/
  stack : ItemStack permissions live loop.mem sp array 4
    (hashItems 0 keySlot fresh [] key)
  /-- All remaining locking bytes come from the selected output. -/
  rest : Core.ScriptRange loop.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- No previous push buffer is live in this interpreter. -/
  empty : Core.Output.Header loop.mem (sp + 288#64) 0 0 0
  /-- The concrete allocator and loader are ready for the next item. -/
  supply : Supply loop.mem 3

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
