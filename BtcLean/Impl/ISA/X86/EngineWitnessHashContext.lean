import BtcLean.Impl.ISA.X86.EngineWitnessHashOrigin

/-!
  # Restoring the locking script after x86-64 HASH160

  Checked claims:
  * The input points to byte two in the active locking script,
    with its original capacity and opcode index one.
  * The reached constructor supplies all stack and tokenizer
    accesses for the next interpreter call.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

variable {heap : Memory}

/-- The actual active tokenizer and stack allocation permit another
Step on the remaining bytes after the two counted opcodes. -/
structure NextLock (heap : Memory) (pk : List UInt8) : Prop where
  /-- Step can read the script and write the stack frame. -/
  access : StepAccess permissions (child old) (window 0) 0x6000 0x9000 pk
  /-- The main stack still has a fourth slot. -/
  space : PushSpace permissions (child old) (window 0) (window 2) 0x9000 pk.length 3 1003
  /-- The locking script is selected with an empty alternate stack. -/
  context : PushContext heap (window 0) 1
  /-- The tokenizer has reached byte two with all remaining bytes intact. -/
  input : Input heap (window 0 + 176) 0x9000 btcdAMD64Slot btcdAMD64OpcodesBase
    btcdAMD64SuccessBase btcdAMD64Barrier pk 2 25
  /-- The tokenizer has no error data. -/
  err : readLE heap (window 0 + 256) 8 = 0
  /-- The tokenizer ordinal still names the byte-one hash opcode. -/
  current : (readLE heap (window 0 + 208) 4).truncate 32 = 1

/-- The original dispatch, live script and saved receiver supply the
exact tokenizer contents and the checked access for the next Step. -/
theorem HashOriginWith.restore {arg : Word} (origin : HashOriginWith m i arg sig h heap)
    (kept : Core.Heap.Preserved live old 296 m heap)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    NextLock heap (Script.payToPubKeyHashScript h) := by
  obtain ⟨_, _, _, _, ret, check, field⟩ := origin
  have clear := (objectsClear ret apart).1
  have outside := (Split.callsAt _ _ _ _ _ ret).1
  obtain ⟨_, _, _, _, success⟩ := id ret
  have engine := (returnedFrame success).engine
  have access := StepAccess.ofParseInput env images image ctx engine stackClear clear
  have space := PushSpace.ofReturned (.of success) env image ctx outside
  have input := check.next
  refine ⟨access, { space with room := by decide }, ?_,
    ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside kept, ?_, ?_, (env.after kept).disabled⟩,
    (field _ _ (by decide) (by decide)).trans check.err, ?_⟩
  · simpa (disch := decide) only [PushContext, field] using check.context
  · exact (field _ _ (by decide) (by decide)).trans input.view.basePtr
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.view.size
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.view.cursor
  · exact fun j hj => (kept.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.capacity
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using input.clear
  rw [field _ _ (by decide) (by decide)]
  exact check.current

/-- The clear-flags caller retains the locking cursor and Step access. -/
theorem HashOrigin.restore (origin : HashOrigin m i sig h heap)
    (kept : Core.Heap.Preserved live old 296 m heap)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    NextLock heap (Script.payToPubKeyHashScript h) :=
  HashOriginWith.restore origin.clear kept env images image ctx

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
