import BtcLean.Impl.ISA.X86.VerifyZeroKeyEqualBytes
import BtcLean.Impl.ISA.X86.VerifyUnlockCompare

/-!
  # The selected comparison service after the empty key

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * Both byte ranges are readable and the comparison result has the specified zero test.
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

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

open Core.StackItems (prior)

variable {invoked : State} {ret : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The import request carries readable arguments from this same
interpreter run and determines the zero test for any comparison reply. -/
structure AtZeroKeyCompare (hash signature : List UInt8) (array fresh : Word)
    (call result target invoked : State) : Prop where
  /-- The locking script reached the four-item comparison handler. -/
  prior : AtZeroKeyEqualVerify hash signature array fresh call result target
  /-- Both linked caller and import transfer executed. -/
  request : CompareCall array fresh target invoked
  /-- The left operand is the digest of the selected public key. -/
  left : CompareInput invoked.mem (invoked.regs 7) (Hash160.hash160 [])
  /-- The right operand is the literal commitment. -/
  right : CompareInput invoked.mem (invoked.regs 6) hash
  /-- An external result is possible on the actual inputs. -/
  possible : ∃ ret, CompareReply invoked ret
  /-- Equality of the independent digest and commitment decides the low-word test. -/
  zero : ∀ ret, CompareReply invoked ret → (ret.truncate 32 = 0 ↔ Hash160.hash160 [] = hash)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
