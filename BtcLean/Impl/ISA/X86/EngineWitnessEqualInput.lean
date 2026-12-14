import BtcLean.Impl.ISA.X86.EngineWitnessEqualLeave

/-!
  # The locking-script cursor after x86-64 EQUALVERIFY

  Checked claims:
  * The charged dispatcher has advanced the current token to byte 24.
  * The same frame supplies the three counted operations, ordinal
    three and original tokenizer, with only the main depth changed.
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

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The engine state before the depth test on EQUALVERIFY success. -/
structure CheckInput (heap : Memory) (pk : List UInt8) : Prop where
  /-- The same locking script remains selected. -/
  context : PushContext heap (window 0) 1
  /-- The tokenizer points at the remaining byte. -/
  input : Input heap (window 0 + 176) 0x9000 btcdAMD64Slot btcdAMD64OpcodesBase
    btcdAMD64SuccessBase btcdAMD64Barrier pk 24 25
  /-- The error data word remains zero. -/
  err : readLE heap (window 0 + 256) 8 = 0
  /-- The tokenizer has just read the fourth opcode. -/
  current : (readLE heap (window 0 + 208) 4).truncate 32 = 3
  /-- Step has yet to advance the engine's opcode index. -/
  index : readLE heap (window 0 + 160) 8 = 3
  /-- The direct commitment push added no charge. -/
  charge : readLE heap (window 0 + 376) 8 = 3

/-- The checked read and charge supply the cursor, ordinal and
operation count even after the nested comparison and verification. -/
theorem EqualReturns.input (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key u y left right)
    (test : TestedEqual m sig h signature key s t v u)
    (call : EqualCall m sig h signature key z s)
    (env : Setup permissions live old m) (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    CheckInput result.mem (Script.payToPubKeyHashScript h) := by
  rw [run.memory]
  obtain ⟨⟨_, w, _, _, check, _, entry⟩, _⟩ := call
  have field := (done.higher test).engine entry.engine
  have kept := done.kept
  have input := check.next
  refine ⟨?_, ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside kept, ?_, ?_,
    (env.after kept).disabled⟩, (field _ _ (by decide) (by decide)).trans check.err, ?_,
    (field _ _ (by decide) (by decide)).trans check.position,
    (field _ _ (by decide) (by decide)).trans check.charged⟩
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

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
