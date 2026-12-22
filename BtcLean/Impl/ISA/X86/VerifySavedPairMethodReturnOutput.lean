import BtcLean.Impl.ISA.X86.VerifySavedPairMethodReturnResult
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerOutput
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodOutput

/-!
  # Publishing the flagged checker result

  The helper writes the actual Boolean. On failure the original
  consensus mask still skips NULLFAIL and the helper reports success.

  Checked claims:
  * Both outcomes write the interpreter slot and preserve both callers.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The original output byte receives the returned Boolean and
the helper reaches its ordinary success epilogue. -/
theorem ReturnedMethod.output
    (h : ReturnedMethod flags hash signature key ptr address origin target u z back ok)
    (size : hash.length = 20) :
    ∃ t, CheckedTrace permissions back t ∧ t.pc = coreAMD64EvalCheckSigBase + 605 ∧
      t.mem = storeLE 1 back.mem (sp + 178) (if ok then 1 else 0) ∧ t.fsBase = 0x6000 ∧
      t.regs 4 = helperSP ∧ t.regs 0 = 1 := by
  have code := h.memory.source.checkSigCode size
  have ex : UserSpan permissions.executable coreAMD64EvalCheckSigBase
      coreAMD64EvalCheckSig.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, _, ⟨_, _, _, _, gate, _⟩, _, kept⟩ := h.preserved
  have clear := (kept 13 (by decide)).trans gate.kept.2.1
  have dst := (kept 15 (by decide)).trans gate.kept.2.2.2.2.2
  have result : CheckedArrives permissions back (fun z =>
      z.pc = coreAMD64EvalCheckSigBase + 594 ∧
      z.mem = storeLE 1 back.mem (sp + 178) (if ok then 1 else 0) ∧
      z.fsBase = back.fsBase ∧ z.regs 4 = helperSP ∧ z.regs 0 = 1) := by
    cases ok
    · have path := Eval.Consensus.negative (fs := back.fsBase) (f := back.flags) code ex
        h.frame.1 h.result.2 clear dst (writable (by decide) (by decide)) (readable (by decide))
        (separate (by decide) (by decide) (by decide)) h.success
      rw [← h.result.1] at path
      exact path
    have path := positive (fs := back.fsBase) (f := back.flags) code ex h.frame.1
      h.result.2 dst (writable (by decide) (by decide))
    rw [← h.result.1] at path
    exact path
  obtain ⟨_, z, path, pc, mem, tls, top, one⟩ := result
  have trace : CheckedTrace permissions back z := path
  obtain ⟨n, count, room⟩ := h.memory.direct size
  have measured : readLE z.mem (helperSP + 76) 4 = word n := by
    rw [mem]
    exact ((separate (by decide) (by decide) (by decide) :
      DisjointRead (sp + 178) 1 (helperSP + 76) 4).read_store ..).trans count
  obtain ⟨_, t, steps, next, seg, same, regs⟩ := localCode
    (fs := z.fsBase) (f := z.flags) (Eval.preserve trace code ex) ex top
      (readable (by decide)) measured room
  rw [← pc] at steps
  exact ⟨t, trace.trans steps, next, same.trans mem, seg.trans (tls.trans h.frame.2.1),
    (congrFun regs 4).trans top, (congrFun regs 0).trans one⟩

/-- The designated Boolean store preserves both callers, the
reader, alternate stack, source and two active input vectors. -/
theorem ReturnedMethod.stored
    (h : ReturnedMethod flags hash signature key ptr address origin target u z back ok) :
    let heap := storeLE 1 back.mem (sp + 178) (if ok then 1 else 0)
    Source hash heap true ∧ CheckCaller flags signature key origin heap ∧
    MainStack permissions live heap sp (Core.SequencePool.headers 4) 4
      [(ptr, signature), (address, key)] ∧
    readLE heap (sp + 178) 1 = (if ok then 1 else 0) := by
  have data := h.memory
  have caller := h.caller
  refine ⟨data.source.after ?_, ⟨caller.1.after ?_, ?_⟩, data.stack.after ?_ ?_, ?_⟩
  · intro a n safe
    exact (safe.1.2.2.1.storeField 178 1 (by decide)).read_store ..
  · intro a n safe
    exact (safe.2.2.2.1.storeField 70 1 (by decide)).read_store ..
  · simp (disch := apply separate <;> decide) only [Core.Output.Header, DisjointRead.read_store]
    exact caller.2
  · apply data.stack.header.after
    intro i hi
    exact ((separate (by decide) (by decide) (by decide) :
      DisjointRead (sp + 178) 1 (sp + 1984#64) 24).field i _ hi).read_store ..
  · intro a n away
    exact (away _ _ (held (by decide))).read_store ..
  rw [Btcd.RiscV.readByte]
  cases ok <;> simp [storeLE]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
