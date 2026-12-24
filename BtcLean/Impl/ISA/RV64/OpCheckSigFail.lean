import BtcLean.Impl.ISA.RV64.ExecuteDerLeave
import BtcLean.Impl.ISA.RV64.OpCheckSigClassify
import BtcLean.Impl.ISA.RV64.OpCheckSigRejected
import BtcLean.Impl.ISA.RV64.OpCheckSigVerdict

/-!
  # The two exits of the RV64 CHECKSIG error test

  A script error leaves the opcode at once. A failed parse is not an error of
  the script, and the opcode goes on with the answer false.

  Checked claims:
  * After a broken DER rule the opcode returns the script error to its caller.
  * After a failed parse it reaches the test of the result with false.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (DerFailure)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {m : Memory}
  {failure : DerFailure} {tag value : Word} {spent : Nat} {s : State}

/-- A broken DER rule leads to the return of its script error. -/
theorem Classified.reject
    (at_ : Classified p H S V E a c flags script sig key (.encoding failure) tag value spent m s)
    (frame : Frame p H S V E a c script sig key) :
    Served p lib (Rejected p H a c failure spent m) s := by
  have held := frame.place.held
  have top := frame.top
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have read : Span p.readable a.sp 1104 := by
    simpa [word] using held.high (off := 0) (n := 1104) held.read (by omega)
  have ret := leaveDerErrorWith (r := s.regs) (at_.paused.env.code _ opcode).2
    (frame.code _ opcode) read frame.place.aligned.1 at_.stack
    (by rw [at_.bit, show tag = _ from at_.issue.1]; rfl) at_.paused.slots.link frame.even
  rw [← at_.pc] at ret
  obtain ⟨_, t, path, _, jump, pc, sp, g, mem, t10, t11⟩ := ret
  exact .code (path.tail jump) (.done {
    pc := pc
    stack := sp
    thread := g.trans at_.thread
    outer := by rw [mem]; exact at_.paused.slots.outer
    outcome := by
      rw [t10, t11, at_.words.1, at_.words.2, mem]
      exact at_.issue
    step := by rw [mem]; exact at_.paused.step })

/-- A failed parse leads to the test of the result with false. -/
theorem Classified.skip
    (at_ : Classified p H S V E a c flags script sig key .malformed tag value spent m s)
    (frame : Frame p H S V E a c script sig key) :
    Served p lib (Verdict p H S V E a c flags script sig key false spent m) s := by
  have held := frame.place.held
  have top := frame.top
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have read : Span p.readable a.sp 1104 := by
    simpa [word] using held.high (off := 0) (n := 1104) held.read (by omega)
  have next := skipSigVerifierWith (r := s.regs) (at_.paused.env.code _ opcode).2
    (frame.code _ opcode) read frame.place.aligned.1 at_.stack
    (by rw [at_.bit, show tag = _ from at_.issue.1]; rfl)
    (by rw [at_.words.1, show tag = _ from at_.issue.1]; decide)
  rw [← at_.pc] at next
  exact Served.block next fun t ⟨pc, t10, sp, g, t11, _, t16, mem⟩ => .done {
    site := .inl ⟨pc, by rw [t10]; rfl, t11.trans at_.paused.slots.size,
      t16.trans at_.paused.slots.engine⟩
    stack := sp
    thread := g.trans at_.thread
    paused := by rw [mem]; exact at_.paused }

end BtcLean.Impl.ISA.RV64.OpCheckSig
