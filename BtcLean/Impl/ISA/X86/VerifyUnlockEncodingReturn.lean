import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingFlags

/-!
  # The checked return from CheckSignatureEncoding

  Both encoding routines are leaf calls on this path. Each
  result records the exact CALL, checked RET, successful return
  register and the surviving callee-saved registers.

  Checked claims:
  * The original guard and return link are read from memory.
  * The signature helper restores the saved registers and returns one.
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

/-- An encoding helper returns successfully to its actual caller,
preserving all memory outside the child frame. -/
structure Encoded (pc link slot : Word) (s entry t : State) : Prop where
  /-- The real call reached this helper. -/
  call : EncodingCall pc link slot s entry
  /-- The checked path ends at a linked RET. -/
  run : ∃ middle, CheckedTrace permissions entry middle ∧ Returns permissions middle (· = t)
  /-- The continuation is the one pushed by CALL. -/
  next : t.pc = link
  /-- EAX holds the successful encoding result. -/
  success : t.regs 0 = 1
  /-- The thread, direction and stack are restored. -/
  frame : t.regs 4 = helperSP ∧ t.fsBase = 0x6000 ∧ t.directionFlag = false
  /-- Only nested call storage can have changed. -/
  reads : Scan.Framed s.mem t.mem findSP 192
  /-- The restored registers retain the original inputs. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = s.regs j

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On the flags-clear execution with a nonempty signature the
actual encoding helper returns one to EvalChecksig +662. -/
theorem AtEncoding.checkedSignature
    (h : AtEncoding hash signature key ptr address array buffer v u last s t done out first)
    (size : hash.length = 20) (pos : 0 < signature.length) (limit : signature.length ≤ 520) :
    ∃ sigEntry signed, Encoded coreAMD64CheckSignatureEncodingBase
      (coreAMD64EvalCheckSigBase + 662) array first sigEntry signed ∧
      sigEntry.regs 2 = registers 9 := by
  obtain ⟨sigEntry, call, status, code⟩ := h.invoke size
  obtain ⟨middle, steps, pc, mem, top, fs⟩ := h.flags call code pos limit
  have reads : Scan.Framed first.mem middle.mem findSP 192 := by
    rw [mem, signatureSaves]
    exact Scan.Framed.write (by decide) call.savedFrame
  have link : readLE middle.mem (findSP + 184) 8 = coreAMD64EvalCheckSigBase + 662 := by
    simp (disch := first | apply separate <;> decide | fail) only
      [mem, signatureSaves, Eval.CheckSig.prologue, DisjointRead.read_store]
    rw [call.mem]
    exact Scan.read_eight _ _ _
  have canary : readLE middle.mem (findSP + 120#64) 8 = readLE middle.mem
      (middle.fsBase + 40) 8 := by
    rw [fs, reads (0x6000 + 40) 8 (separate (by decide) (by decide) (by decide)), mem,
      signatureSaves]
    exact Scan.read_eight _ _ _
  have ex : UserSpan permissions.executable coreAMD64CheckSignatureEncodingBase
      coreAMD64CheckSignatureEncoding.size := executable (by decide) (by decide +kernel)
  obtain ⟨before, signed, path, decoded, ret, target, same, seg, rsp, ax, bx, bp,
    a, b, c, d, _⟩ := signatureReturn (f := middle.flags) (Eval.preserve steps code ex) ex
      top (readable (by decide)) (by rw [fs]; exact readable (by decide)) canary
      (by rw [link]; decide)
  rw [← pc] at path
  have trace : CheckedTrace permissions middle signed := path.tail ret
  refine ⟨sigEntry, signed, ⟨call, ⟨middle, steps, before, signed, path, decoded, ret, rfl⟩,
    target.trans link, ax, ⟨rsp, seg.trans fs,
      trace.direction.trans (steps.direction.trans call.frame.2.2)⟩,
    by rw [same]; exact reads, ?_⟩, status⟩
  simp (disch := first | apply separate <;> decide | fail) only
    [mem, signatureSaves, Eval.CheckSig.prologue, DisjointRead.read_store, Scan.read_eight]
    at bx bp a b c d
  intro j hj
  refine Eq.trans ?_ (call.saved j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
