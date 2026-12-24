import BtcLean.Impl.ISA.X86.VerifyZeroKeyBooleanStack
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBooleanTest

/-!
  # The comparison result and pending OP_CHECKSIG

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The Boolean test sees the exact comparison bit, caller and next opcode.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {s t u : State} {ptr : Word}

open Core.StackItems (prior)
open StackCopy (DataAllocation)

variable {flags : Script.Flags} {hash signature : List UInt8} {address array fresh : Word}
  {call result target invoked out w alloc : State}

/-- The reached state after publication has the original signature
and key below the canonical result and still points at CHECKSIG. -/
structure ZeroKeyBooleanTest (hash signature : List UInt8) (array : Word)
    (target u t : State) : Prop where
  /-- The selected allocation path leads to the linked test. -/
  via : ∃ w alloc, BooleanStep hash [] array u w alloc t
  /-- The one-byte destination is available outside the two active operands. -/
  fresh : DataAllocation (releaseLive array (zeroKeyItems signature))
    permissions (Core.SequencePool.payload 2) 1
  /-- The earlier interpreter and external bytes are preserved. -/
  reads : ComparedReads target.mem t.mem
  /-- The occupied end includes the third vector in both cases. -/
  header : Core.Output.Header t.mem (sp + 1984#64) array (array + 72) (array + 96)
  /-- The signature and the null key remain in the original two slots. -/
  pair : Eval.Payload.Initial.Entries permissions live t.mem array 4 (zeroKeyItems signature)
  /-- The top vector represents the actual equality decision. -/
  item : let yes := decide (Hash160.hash160 [] = hash)
    Core.Output.Holds t.mem (array + 48) (booleanPtr yes)
      (booleanPtr yes + word yes.toNat) (booleanBytes yes)
  /-- The next opcode is still pending. -/
  rest : Core.ScriptRange t.mem (data + 24) (data + 25) [172]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every comparison response reaches the actual test with the
original caller and both active operands in their separate slots. -/
theorem testZeroKeyBoolean
    (site : AtZeroKeyCompare hash signature array fresh call result target invoked)
    (prior : ZeroKeyOperands hash signature array fresh target out u)
    (h : ZeroKeyOriginal flags signature s u.mem) (size : hash.length = 20) :
    ∃ t, ZeroKeyBooleanTest hash signature array target u t ∧
      ZeroKeyOriginal flags signature s t.mem := by
  obtain ⟨w, alloc, t, path⟩ := placeZeroKeyBoolean site prior size
  obtain ⟨_, _, _, pushed, _, handler⟩ := site.prior.1
  have keep := path.readsZeroKey prior
  refine ⟨t, ⟨⟨w, alloc, path⟩, ?_, keep, path.headerZeroKey prior, path.pairZeroKey prior, ?_, ?_⟩,
    h.after (path.preservesZeroKey prior pushed.1)⟩
  · rw [pushed.1]
    have room := (prior.earlier.reserve (cap := 20) (by decide)).array (count := 4) (by decide)
    exact room.payloadFresh access (by simp) (by decide)
  · rw [path.mem]
    exact placedItem _ path.globals pushed.1
  apply handler.rest.after
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  have safe : External (data + 24) 1 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have eq := keep.1 _ _ safe
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
