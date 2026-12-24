import BtcLean.Impl.ISA.X86.VerifyItemEncodingChecked
import BtcLean.Impl.ISA.X86.EvalPayloadExcessRelease
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagRelease

/-!
  # Releasing the reader on a signature encoding error with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * An encoding error reaches +1438 with the same error and result.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Eval.Payload.Sequence (occupied)


/-- The reached signature error releases its own reader and resumes
at the interpreter guard check, preserving the zero result. -/
theorem ItemEncodingFailure.release
    (h : ItemEncodingFailure flags signature key ptr address array s t u)
    (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (del : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete s.mem)
    (data : readLE s.mem (sp + 288#64) 8 = reader 20)
    (limit : readLE s.mem (sp + 304#64) 8 = reader 20 + word 20) :
    ∃ back, Eval.Payload.ViaDelete permissions
        (Eval.Payload.Sequence.occupied live array 4 [(ptr, signature), (address, key)]) respond
        coreAMD64EvalScriptBase sp (reader 20) 20 u back ∧
      back.pc = coreAMD64EvalScriptBase + 1438 ∧ back.fsBase = 0x6000 ∧
      back.regs 5 = sp + 1840 ∧ back.regs 14 = 0 ∧
      back.mem = storeLE 8 u.mem (sp - 8) (coreAMD64EvalScriptBase + 1438) := by
  have ex := executable (a := coreAMD64EvalScriptBase) (n := coreAMD64EvalScript.size)
    (by decide) (by decide +kernel)
  have loaded := region_mapped (Eval.preserve h.trace image ex) 0 2048
  have run := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at loaded run
  have field (off : Word) (fit : off.toNat + 8 ≤ 1856) :
      readLE u.mem (sp + off) 8 = readLE s.mem (sp + off) 8 := by
    rw [h.mem]
    apply h.encoding.reads
    · have g := (separate (by decide) (by decide) (by decide) :
        DisjointRead findSP 192 sp 1856).field off.toNat 8 fit
      simpa using g
    intro _
    have g := (separate (by decide) (by decide) (by decide) :
      DisjointRead (registers 9) 4 sp 1856).field off.toNat 8 fit
    simpa using g
  have call := Eval.Payload.Excess.call (f := u.flags) (fs := u.fsBase) (n := 20)
    loaded (readable (by decide)) (writable (by decide) (by decide))
    h.frame.2.1 h.frame.2.2 h.alt.1 h.alt.2.2 h.alt.2.1
    ((field _ (by decide)).trans data) ((field 304 (by decide)).trans limit)
    (by decide) (by decide) run
  rw [← h.pc] at call
  obtain ⟨_, req, trace, pc, fs, stack, saved, value, arg, len, effect⟩ := call
  have link : readLE req.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 1438 := by
    rw [effect, Scan.read_eight]
  have reached : req.pc = coreAMD64SizedDeleteBase := pc
  have route : CheckedTrace permissions u req := trace
  have dx : UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size :=
    executable (by decide) (by decide +kernel)
  let keep := Eval.Payload.Sequence.occupied live array 4 [(ptr, signature), (address, key)]
  have abi := VerifyWitness.resume_abi keep req 0
  refine ⟨VerifyWitness.resume req 0, ⟨req, ⟨route, pc, ?_, ?_, stack, by decide,
      readable (by decide), link, by decide, arg, by decide, len⟩, deleteAt reached, abi⟩,
    ?_, fs.trans h.frame.1, (abi.2.2.2.1 5 (by decide)).trans saved,
    (abi.2.2.2.1 14 (by decide)).trans value, ?_⟩
  · rw [reached]
    exact Eval.preserve (h.trace.trans route) del dx
  · rw [reached]
    exact dx
  · rw [abi.1, stack, link]
  change req.mem = _
  exact effect

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
