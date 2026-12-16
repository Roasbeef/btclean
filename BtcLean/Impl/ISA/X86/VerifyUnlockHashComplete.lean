import BtcLean.Impl.ISA.X86.VerifyUnlockHashDepth

/-!
  # The completed x86-64 OP_HASH160 stack update

  The digest now occupies the third stack slot, replacing the key
  copy. This endpoint precedes the next position increment and
  makes no assumption about whether the expected hash will match.

  Checked claims:
  * Each hash response path reaches the interpreter at +723 with
    three owned items, two charges and the remaining 23 bytes.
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

variable {returned alloc request stub copied ended : State} {r : Nat → Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.StackItems

variable {released after : State} {a : Word} {n : Nat}

/-- The real caller has published the digest, released its original
temporary and checked the new combined depth. -/
structure HashComplete (hash signature key : List UInt8) (ptr address array fresh : Word)
    (call result ended : State) : Prop where
  /-- The response, transfer and both releases belong to one execution. -/
  via : ∃ copied released after,
    CopyPath hash signature key ptr address array fresh call result copied ∧
    Released signature key ptr address array fresh copied released after ∧
    DepthChecked after ended
  /-- Execution is ready to advance the completed opcode position. -/
  pc : ended.pc = coreAMD64EvalScriptBase + 723
  /-- The pointer, upper bound and two operation charges are retained. -/
  control : ∃ r, ended.fsBase = 0x6000 ∧ Eval.Live sp (r 6) ended.regs ∧
    Control r (readLE call.mem (sp + 108#64) 4) ended.mem
  /-- The original two entries are below the independent computed hash. -/
  stack : MainStack permissions live ended.mem sp array 4
    (hashItems ptr address fresh signature key)
  /-- The expected hash push and following checks remain unread. -/
  rest : Core.ScriptRange ended.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The loader and counter still permit another payload allocation. -/
  supply : Supply ended.mem 3

/-- The handler updates the caller's live stack with the computed
digest, then reaches the next opcode boundary via the actual depth check. -/
theorem CopyPath.complete
    (h : CopyPath hash signature key ptr address array fresh call result copied)
    (size : hash.length = 20) :
    ∃ ended, HashComplete hash signature key ptr address array fresh call result ended := by
  obtain ⟨returned, request, alloc, stub, base, reserve, transfer, done⟩ := h
  have ready := done.prepared base reserve transfer size
  obtain ⟨released, after, del⟩ := done.release base.release ready
  obtain ⟨t, checked⟩ := del.depth ready
  obtain ⟨r, script, ctrl⟩ := ready.control
  have stack := del.stack done base.release reserve ready.stack
  have kept := ctrl.after (del.retained ready.stack) del.image
  have rest := del.remaining ready size
  refine ⟨t, ⟨copied, released, after, ?_, del, checked⟩, checked.2.1, ⟨r, checked.2.2.2.1,
    ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ⟨returned, request, alloc, stub, base, reserve, transfer, done⟩
  · rw [← script, ← del.regs.1.2.2]
    exact checked.2.2.2.2
  · rw [checked.2.2.1]
    exact kept
  · rw [checked.2.2.1]
    exact stack
  · rw [checked.2.2.1]
    exact rest
  rw [checked.2.2.1]
  exact del.supply

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Given the two complete nonempty pushes and the selected legacy
key-hash program, the linked OP_HASH160 finishes with signature,
key and HASH160 of the key, for all four service scratch choices. -/
theorem stackHash {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address fresh call result =>
        ∃ ended, HashComplete hash signature.data key.data ptr address array fresh
          call result ended) := by
  apply (copyResult seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth _ _ _ _
  rintro ⟨_, path⟩
  exact path.complete size

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
