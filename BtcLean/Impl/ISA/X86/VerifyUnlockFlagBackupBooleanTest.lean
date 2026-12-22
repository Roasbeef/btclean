import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBooleanStack

/-!
  # A canonical Boolean under the original flag word

  The test uses the actual release and the selected allocation path.
  The selector, copy and end-pointer stores preserve the caller.

  Checked claims:
  * Either comparison result leaves the same active pair and unread CHECKSIG.
  * The third slot holds the canonical empty or one-byte Boolean.
  * Both saved frames and the conditional P2SH copy remain intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u : State} {ptr : Word}

open Core.StackItems (prior)
open StackCopy (DataAllocation)

variable {flags : Script.Flags} {hash signature key : List UInt8} {address array fresh : Word}
  {call result target invoked out w alloc : State}

/-- The reached state after publication has the original signature
and key below the canonical result and still points at CHECKSIG. -/
structure BooleanTest (hash signature key : List UInt8) (array ptr address : Word)
    (target u t : State) : Prop where
  /-- The selected allocation path leads to the linked test. -/
  via : ∃ w alloc, BooleanStep hash key array u w alloc t
  /-- The one-byte destination is available outside the two active operands. -/
  fresh : DataAllocation (releaseLive array [(ptr, signature), (address, key)])
    permissions (Core.SequencePool.payload 2) 1
  /-- The earlier interpreter and external bytes are preserved. -/
  reads : ComparedReads target.mem t.mem
  /-- The occupied end includes the third vector in both cases. -/
  header : Core.Output.Header t.mem (sp + 1984#64) array (array + 72) (array + 96)
  /-- The older two items remain separately owned in their original storage. -/
  pair : Eval.Payload.Appended permissions live t.mem array 4 [(ptr, signature), (address, key)]
  /-- The top vector represents the actual equality decision. -/
  item : let yes := decide (Hash160.hash160 key = hash)
    Core.Output.Holds t.mem (array + 48) (booleanPtr yes)
      (booleanPtr yes + word yes.toNat) (booleanBytes yes)
  /-- The next opcode is still pending. -/
  rest : Core.ScriptRange t.mem (data + 24) (data + 25) [172]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every comparison response reaches the actual test with the
original caller and both active operands in their separate slots. -/
theorem testBoolean
    (site : AtCompare hash signature key ptr address array fresh call result target invoked)
    (prior : ReleasedOperands hash signature key ptr address array fresh target out u)
    (h : Original flags signature key s u.mem) (size : hash.length = 20) :
    ∃ t, BooleanTest hash signature key array ptr address target u t ∧
      Original flags signature key s t.mem := by
  obtain ⟨w, alloc, t, path⟩ := placeBoolean site prior size
  obtain ⟨_, _, _, pushed, _, handler⟩ := site.prior.1
  have keep := path.reads prior
  refine ⟨t, ⟨⟨w, alloc, path⟩, ?_, keep, path.header prior, path.pair prior, ?_, ?_⟩,
    h.after (path.preserves prior pushed.1)⟩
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
