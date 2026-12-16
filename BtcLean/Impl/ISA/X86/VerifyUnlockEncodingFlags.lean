import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingInvoke

/-!
  # The measured signature and the zero-policy success branch

  The actual caller owns both vector records. In particular the
  signature bounds are outside all six callee saves. We can
  therefore use the original nonemptiness proof at the load.

  Checked claims:
  * The checked signature helper reads the live, distinct bounds.
  * Its guard and six register saves occupy the prior frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- The stack guard and saved words for the signature helper follow
its frame convention below the caller's pushed link. -/
def signatureSaves (s t : State) : Memory :=
  storeLE 8 (Eval.CheckSig.prologue t.mem findSP t.regs) (findSP + 120)
    (readLE s.mem (0x6000 + 40) 8)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The measured input takes the nonempty branch and tests the
disabled flags. It reaches the success block with all saves in place. -/
theorem AtEncoding.flags
    (h : AtEncoding hash signature key ptr address array buffer v u last s t done out first)
    (call : EncodingCall coreAMD64CheckSignatureEncodingBase
      (coreAMD64EvalCheckSigBase + 662) array first sigEntry)
    (code : Mapped coreAMD64CheckSignatureEncodingBase coreAMD64CheckSignatureEncoding sigEntry.mem)
    (pos : 0 < signature.length) (limit : signature.length ≤ 520) :
    ∃ middle, CheckedTrace permissions sigEntry middle ∧
      middle.pc = coreAMD64CheckSignatureEncodingBase + 106 ∧
      middle.mem = signatureSaves first sigEntry ∧
      middle.regs 4 = findSP + 96 ∧ middle.fsBase = 0x6000 := by
  have ex : UserSpan permissions.executable coreAMD64CheckSignatureEncodingBase
      coreAMD64CheckSignatureEncoding.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, z, saved, pc, tls, mem, top, arg, flags⟩ :=
    signatureSave (sp := findSP) (fs := sigEntry.fsBase) (f := sigEntry.flags)
      code ex call.frame.1 (writable (by decide) (by decide))
  rw [VectorFrame.addZero, ← call.pc] at saved
  have trace : CheckedTrace permissions sigEntry z := saved
  have seg := tls.trans call.frame.2.1
  have reads : Scan.Framed first.mem z.mem findSP 192 := mem.symm ▸ call.savedFrame
  have gap : DisjointRead findSP 192 array 96 := h.stack.apart (held (by decide))
  have actual : readLE z.mem array 8 ≠ readLE z.mem (array + 8) 8 := by
    rw [reads array 8 (by simpa using gap.field 0 8 (by decide)),
      reads (array + 8) 8 (gap.field 8 8 (by decide))]
    exact h.nonempty pos limit
  have access : UserSpan permissions.readable array 96 := h.stack.storage.2.2.1.2.1
  obtain ⟨_, middle, path, next, fs, updated, rsp⟩ :=
    signatureFlags (fs := z.fsBase) (f := z.flags) (Eval.preserve trace code ex)
      ex top (arg.trans call.args.1) (flags.trans call.args.2)
      (by simpa using access.field 0 16 (by decide)) actual
      (by rw [seg]; exact readable (by decide)) (writable (by decide) (by decide))
  rw [← pc] at path
  refine ⟨middle, trace.trans path, next, ?_, rsp, fs.trans seg⟩
  rw [updated, seg, reads _ _ (separate (by decide) (by decide) (by decide)), mem]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
