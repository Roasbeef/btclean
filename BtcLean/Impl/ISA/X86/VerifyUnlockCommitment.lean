import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralAdvance

/-!
  # The x86-64 P2PKH locking commitment

  The reader cursor advances only after GetScriptOp succeeds.
  The opcode position increments first, before the call.

  Checked claims:
  * Each choice of the four hash-service scratch ranges reaches
    the commitment with three owned items and two charges.
  * The original 23 unread bytes and nil reader survive.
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
structure AtCommitment (hash signature key : List UInt8) (ptr address array fresh : Word)
    (ended loop : State) : Prop where
  /-- The checked loop advanced from the completed HASH160. -/
  path : Looped hash (data + 2) ended loop
  /-- The old array holds the signature, key and computed digest. -/
  stack : MainStack permissions live loop.mem sp array 4
    (hashItems ptr address fresh signature key)
  /-- All remaining locking bytes come from the selected output. -/
  rest : Core.ScriptRange loop.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- No previous push buffer is live in this interpreter. -/
  empty : Core.Output.Header loop.mem (sp + 288#64) 0 0 0
  /-- The concrete allocator and loader are ready for the next item. -/
  supply : Supply loop.mem 3

/-- With an unread commitment, the completed hash iteration selects
the reader without modifying the active stack, script or loader. -/
theorem HashComplete.advance
    (stack : HashComplete hash signature key ptr address array fresh call result ended)
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (sha : RipemdAt key call done ripemd)
    (ripe : RipemdFinished key scratch ripemd fin result)
    (size : hash.length = 20) :
    ∃ loop, AtCommitment hash signature key ptr address array fresh ended loop := by
  obtain ⟨frame, regs, active, empty⟩ := h.literalFrame sha ripe stack size
  obtain ⟨_, tls, _, _, _, _, _, iter, _⟩ := stack.control
  obtain ⟨loop, run⟩ := frame.advance stack.pc tls regs active iter stack.rest.live
  refine ⟨loop, run, run.stack stack.stack, stack.rest.after ?_, ?_,
    stack.supply.path run.path⟩
  · intro i hi
    have gap : DisjointRead (sp + 108#64) 4 (data + 2) 23 :=
      separate (by decide) (by decide) (by decide)
    have k : i < 23 := by simpa [size] using hi
    rw [run.mem]
    exact Scan.Framed.byte (m := ended.mem) (fun _ _ h => h.read_store _ _) gap k
  rw [run.mem]
  exact empty.after fun i hi =>
    ((DisjointRead.atOffsets sp (dst := 108#64) (src := 288#64)
      (width := 4) (count := 24) (by decide)).field i 8 hi).read_store _ _

/-- The selected script reaches its commitment at +490 with the
same three occupied slots and all four earlier scratch choices. -/
theorem reachCommitment {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address fresh call result => ∃ ended loop,
        HashComplete hash signature.data key.data ptr address array fresh call result ended ∧
        AtCommitment hash signature.data key.data ptr address array fresh ended loop) := by
  apply (stackHash seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth h sha ripe _
  rintro ⟨ended, stack⟩
  obtain ⟨loop, entry⟩ := stack.advance h sha ripe size
  exact ⟨ended, loop, stack, entry⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
