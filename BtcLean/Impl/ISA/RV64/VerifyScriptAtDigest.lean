import BtcLean.Impl.ISA.RV64.VerifyScriptSignatureCopied

/-!
  # The call of the signature hash for any script code

  The method removes the hash type from its copy of the signature. It passes
  the type, the transaction and the script code to SignatureHash.

  Checked claims:
  * The callee receives the last byte of the signature as its hash type.
  * The remaining signature and the key are ready for verification.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open Core.SequencePool (signatureBuffer)
open VerifySequencePool (permissions respond move)
open VerifySequenceFixture (access executable imageIndex kept)
open VerifyWitness (away sp allocate)
open Tokenizer (word)
open Scan (Framed)
open KeyHash
open KeyHash.Bip66 (argument)
open ScriptDelete (Steps respondDelete resultBuffer reallocEntry resultObject)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap out : Memory} {array buffer ptr address : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t u v w : State} {n : Nat}
  {method : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- The method stands at the entry of SignatureHash. -/
structure AtDigest (script code signature key : List UInt8) (buffer ptr address array : Word)
    (r : Nat → Word) (method : UInt8) (s t : State) : Prop where
  /-- Library calls lie on this path. -/
  path : Steps s t
  /-- Control is at the hash routine. -/
  pc : t.pc = coreRV64SignatureHashBase
  /-- The routine receives the transaction, the type and the script code. -/
  args : HashArgs method t.mem t.regs
  /-- The method keeps its pointers in preserved registers. -/
  live : CheckerLive s.regs t.regs ∧ t.regs 8 = 0x4800 ∧ t.regs 9 = deleteFrame + 8 ∧
    t.regs 19 = checkFrame + 56 ∧ t.regs 21 = deleteFrame + 32 ∧ t.regs 22 = checkedKey
  /-- The vector ends before the hash type. -/
  fields : SignatureFields t.mem signature.length
    (signatureBuffer + word signature.dropLast.length)
  /-- The vector holds the signature without its hash type. -/
  payload : Core.ScriptRange t.mem signatureBuffer
    (signatureBuffer + word signature.dropLast.length) signature.dropLast
  /-- The inputs and the saved registers are intact. -/
  memory : CheckerInputs 0 script code signature key buffer ptr address array r s.regs t.mem
  /-- The writes stay in the checker's frame and the allocation. -/
  confined : Local s.mem t.mem

/-- The hash routine is called with the last byte of the signature. -/
theorem SignatureCopied.callHash (h : SignatureCopied script code signature key buffer ptr
    address array r s t) (args : CheckerArgs flags 0 array s.regs)
    (last : signature.getLast? = some method) (bound : signature.length ≤ 520)
    (keyBound : key.length ≤ 65) :
    ∃ out, AtDigest script code signature key buffer ptr address array r method s out := by
  have pos := h.memory.inputs.store.signed
  have mapped := h.memory.inputs.image.mapped h.memory.inputs.size
    (imageIndex coreRV64CheckECDSASignatureBase) (code := coreRV64CheckECDSASignature)
    rfl (by decide +kernel)
  have ex := executable .checkECDSA (by decide +kernel)
  obtain ⟨cut, readableByte, mode, view⟩ := signatureModeByte h.copied last bound
  obtain ⟨a, run, pc, byte, liveAt, after⟩ :=
    checkerTakeMode mapped ex h.held args.2.2.2.2.2.1 pos bound readableByte mode
  rw [← h.pc] at run
  obtain ⟨u, steps, site, inputs, keptRegs, obj, localSig, scr, output, localKey, same⟩ :=
    checkerHashCallWith (bits := argument flags) (run.mapped mapped ex.2) ex args liveAt byte
  rw [← pc] at steps
  have mem := same.trans after
  have frame : Framed t.mem u.mem (deleteFrame + 16) 8 := mem.symm ▸ takeMode_frame _ _
  have low : Framed t.mem u.mem deleteFrame 64 :=
    fun _ _ gap => frame _ _ (gap.storeField 16 8 (by decide))
  refine ⟨u, h.path.append (run.trans steps), site, same.symm ▸ inputs,
    ⟨keptRegs, obj, localSig, scr, output, localKey⟩, ?_, ?_, h.memory.low low keyBound,
    h.confined.trans (.frame fun _ _ gap => low _ _ (gap.storeField 0 64 (by decide)))⟩
  · rw [mem, ← cut]
    exact h.fields.shorten
  rw [← cut]
  have gap : DisjointRead (deleteFrame + 16) 8 signatureBuffer 520 := away (by decide)
  exact view.after fun _ hi => frame.byte gap
    (hi.trans_le (by rw [List.length_dropLast]; omega))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
