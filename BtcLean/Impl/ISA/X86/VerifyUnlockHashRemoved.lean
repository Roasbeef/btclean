import BtcLean.Impl.ISA.X86.VerifyUnlockHashPopped

/-!
  # The x86-64 interpreter after deleting the key copy

  Sized delete returns with two items and a live digest vector. Both
  originals survive at their own addresses, and the four-slot stack
  still has room for the upcoming insertion.

  Checked claims:
  * Every response path returns to +2899 with those allocations,
    the locking cursor, its 23 remaining bytes and two charges.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {u t entry pop : State} {r : Nat → Word}

variable {returned : State}

/-- Popping the top and writing the delete link leave the loop
and guard fields intact. -/
theorem Dropped.retained
    (h : Dropped signature key ptr address array fresh result returned) :
    Retained result.mem returned.mem := by
  refine ⟨h.readAt ?_ ?_, ?_⟩
  · exact separate (by decide) (by decide) (by decide)
  · exact separate (by decide) (by decide) (by decide)
  intro off n _ fit _
  have low : DisjointRead (sp - 8) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  have endPtr : DisjointRead (sp + 1992#64) 8 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  apply h.readAt
  · simpa using low.field off.toNat n fit
  simpa using endPtr.field off.toNat n fit

/-- The response to the reached delete still represents both inputs,
the separate HASH160 result, the loop state and the unread program. -/
structure Removed (hash signature key : List UInt8) (ptr address array fresh : Word)
    (call result returned : State) : Prop where
  /-- The popped entry is the original third allocation. -/
  release : Dropped signature key ptr address array fresh result returned
  /-- Only the signature and the original key remain on the stack. -/
  stack : MainStack permissions live returned.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The temporary vector still stores the complete specification digest. -/
  digest : Core.Output.Holds returned.mem (sp + 960#64) (reader 20) (reader 20 + 20)
    (Hash160.hash160 key)
  /-- The locking script retains the hash push and the two following opcodes. -/
  rest : Core.ScriptRange returned.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- Both charges, the script cursor, call frame and opcode position survive. -/
  control : ∃ r, returned.regs 12 = r 6 ∧
    Control r (readLE call.mem (sp + 108#64) 4) returned.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For the two selected pushes and the actual key-hash script,
each complete hash path retires the duplicate and leaves the original
pair in the same array, alongside a separate live digest vector. -/
theorem afterDrop {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address fresh call result =>
        ∃ returned, Removed hash signature.data key.data ptr address array fresh
          call result returned) := by
  apply (dropCopy seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth h sha ripe out
  rintro ⟨returned, del⟩
  obtain ⟨r, register, ctrl⟩ := h.control sha ripe out
  obtain ⟨digest, rest⟩ := del.remaining out size
  exact ⟨returned, del, del.stack out.stack, digest, rest, r, del.saved.2.2.1.trans register,
    ctrl.after del.retained del.image⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
