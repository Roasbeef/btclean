import BtcLean.Impl.ISA.X86.VerifyZeroKeyOperandPair
import BtcLean.Impl.ISA.X86.VerifyUnlockOperands

/-!
  # The two original slots after OP_EQUALVERIFY

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * Both deletes leave the signature and the empty key below the
    retained comparison result.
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

open Eval.Payload.Initial (zeroKeyItems)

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

open Core.StackItems (prior Contents Owned restrictFresh)

variable {invoked : State} {ret : Word}

open Scan (Framed)

variable {volatile : Nat → Word} {out first second pop : State}

/-- Both linked releases have returned. The same array still contains the
original signature and empty key in order. -/
structure ZeroKeyOperands (hash signature : List UInt8) (array fresh : Word)
    (target out u : State) : Prop where
  /-- The literal and digest releases operated in stack order. -/
  via : ∃ first, OperandRelease out (array + 72) (Core.SequencePool.payload 3)
    (coreAMD64EvalScriptBase + 17816) 15 first ∧
    OperandRelease first (array + 48) fresh (coreAMD64EvalScriptBase + 17868) 14 u
  /-- The first deletion was separate from the three-item prefix. -/
  literal : DataAllocation (releaseLive array (hashItems (signatureSlot signature) 0 fresh signature
      []))
    permissions (Core.SequencePool.payload 3) 20
  /-- The second deletion was separate from the two-item prefix. -/
  digest : DataAllocation (releaseLive array (zeroKeyItems signature)) permissions
    fresh 20
  /-- The digest occupied the third payload pool slot. -/
  slot : fresh = Core.SequencePool.payload 2
  /-- The signature and the null key remain represented. -/
  earlier : Earlier live (zeroKeyItems signature)
  /-- The stack has exactly two occupied slots out of four. -/
  stack : ItemStack permissions live u.mem sp array 4 (zeroKeyItems signature)
  /-- The reader's separate allocation survives both deletions. -/
  readerSpace : DataAllocation (Eval.Payload.Sequence.occupied live array 4
      (zeroKeyItems signature))
    permissions (reader 20) 20
  /-- Control is at the Boolean selector. -/
  pc : u.pc = coreAMD64EvalScriptBase + 17868
  /-- The byte held across both calls still encodes the comparison. -/
  equal : (u.regs 13).truncate 8 = if Hash160.hash160 [] = hash then 1 else 0
  /-- The caller and interpreter fields remain intact. -/
  reads : ComparedReads target.mem u.mem
  /-- The cursor is still immediately before the last opcode. -/
  iter : readLE u.mem (sp + 184#64) 8 = data + 24
  /-- OP_CHECKSIG is still unread. -/
  rest : Core.ScriptRange u.mem (data + 24) (data + 25) [172]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For either comparison result, deleting the commitment and
digest restores the two input items without releasing the reader. -/
theorem ZeroKeyCompared.released (h : ZeroKeyCompared hash signature array fresh v back out)
    (start : AtZeroKeyEqualVerify hash signature array fresh call result v)
    (size : hash.length = 20) (dup : fresh = Core.SequencePool.payload 2)
    (old : Earlier live (zeroKeyItems signature)) :
    ∃ u, ZeroKeyOperands hash signature array fresh v out u := by
  obtain ⟨literal, first, one⟩ := h.popLiteral start size
  obtain ⟨digest, second, two⟩ := h.popDigest start size dup old one
  obtain ⟨_, _, _, _, _, handler⟩ := start.1
  have reads := (h.reads.after one).after two
  have short := popZeroKeyStack h.stack (by simp [hashItems]) one.mem
  have main := popZeroKeyStack (items := (zeroKeyItems signature))
    (ptr := fresh) (bytes := Hash160.hash160 []) short (by simp) two.mem
  have readerOnly := popReader (items := (zeroKeyItems signature))
    (ptr := fresh) (bytes := Hash160.hash160 []) (popReader handler.read.space)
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
