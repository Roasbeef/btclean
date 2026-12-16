import BtcLean.Impl.ISA.X86.VerifyUnlockOperandPair

/-!
  # The two-item stack after the x86-64 EQUALVERIFY operand releases

  The third and fourth items have been removed, but both original
  unlocking items and all four header slots remain. The reader is
  empty and its own twenty-byte allocation has not been freed.

  Checked claims:
  * The same response reaches the selection block with the Boolean
    result, original two items, and unread OP_CHECKSIG intact.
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

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

open Core.StackItems (prior Contents Owned restrictFresh)

variable {invoked : State} {ret : Word}

open Scan (Framed)

variable {volatile : Nat → Word} {out first second pop : State}

/-- Both linked releases have returned. The same array still
contains the original signature and public key in order. -/
structure ReleasedOperands (hash signature key : List UInt8) (ptr address array fresh : Word)
    (target out u : State) : Prop where
  /-- The literal and digest releases operated in stack order. -/
  via : ∃ first, OperandRelease out (array + 72) (payload 3)
    (coreAMD64EvalScriptBase + 17816) 15 first ∧
    OperandRelease first (array + 48) fresh (coreAMD64EvalScriptBase + 17868) 14 u
  /-- The first deletion was separate from the three-item prefix. -/
  literal : DataAllocation (releaseLive array (hashItems ptr address fresh signature key))
    permissions (payload 3) 20
  /-- The second deletion was separate from the two-item prefix. -/
  digest : DataAllocation (releaseLive array [(ptr, signature), (address, key)]) permissions
    fresh 20
  /-- The digest occupied the third payload pool slot. -/
  slot : fresh = payload 2
  /-- The signature and public key retain their original allocations. -/
  earlier : Earlier live [(ptr, signature), (address, key)]
  /-- The stack has exactly two occupied slots out of four. -/
  stack : MainStack permissions live u.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The reader's separate allocation survives both deletions. -/
  readerSpace : DataAllocation (occupied live array 4 [(ptr, signature), (address, key)])
    permissions (reader 20) 20
  /-- Control is at the Boolean selector. -/
  pc : u.pc = coreAMD64EvalScriptBase + 17868
  /-- The byte held across both calls still encodes the comparison. -/
  equal : (u.regs 13).truncate 8 = if Hash160.hash160 key = hash then 1 else 0
  /-- The caller and interpreter fields remain intact. -/
  reads : ComparedReads target.mem u.mem
  /-- The cursor is still immediately before the last opcode. -/
  iter : readLE u.mem (sp + 184#64) 8 = data + 24
  /-- OP_CHECKSIG is still unread. -/
  rest : Core.ScriptRange u.mem (data + 24) (data + 25) [172]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For either comparison result, deleting the commitment and
digest restores the two input items without releasing the reader. -/
theorem Compared.released (h : Compared hash signature key ptr address array fresh v back out)
    (start : AtEqualVerify hash signature key ptr address array fresh call result v)
    (size : hash.length = 20) (dup : fresh = payload 2)
    (old : Earlier live [(ptr, signature), (address, key)]) :
    ∃ u, ReleasedOperands hash signature key ptr address array fresh v out u := by
  obtain ⟨literal, first, one⟩ := h.popLiteral start size
  obtain ⟨digest, second, two⟩ := h.popDigest start size dup old one
  obtain ⟨_, _, _, _, _, handler⟩ := start.1
  have reads := (h.reads.after one).after two
  have short := popStack h.stack (by simp [hashItems]) one.mem
  have main := popStack (items := [(ptr, signature), (address, key)])
    (ptr := fresh) (bytes := Hash160.hash160 key) short (by simp) two.mem
  have readerOnly := popReader (items := [(ptr, signature), (address, key)])
    (ptr := fresh) (bytes := Hash160.hash160 key) (popReader handler.read.space)
  refine ⟨second, ⟨first, one, two⟩, literal, digest, dup, old, main, readerOnly, two.pc,
    ?_, reads, (reads.2 _ _ (by decide)).trans handler.iter, ?_⟩
  · rw [two.same, one.same, h.equal]
  have safe : External (data + 24) 1 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  apply handler.rest.after
  intro i hi
  have kept := reads.1 _ _ ⟨safe.1.field i 1 hi, safe.2.field i 1 hi⟩
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at kept
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) kept

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
