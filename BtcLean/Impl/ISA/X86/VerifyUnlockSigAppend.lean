import BtcLean.Impl.ISA.X86.VerifyUnlockSigSecond

/-!
  # The second insertion writes the PUSHDATA1 length

  The measured length byte lies in the enclosing builder frame. The
  second insert retains its original position across the copy and
  stores the byte at offset one after updating the direct count.

  Checked claims:
  * The second call reaches the same import with offset one.
  * The checked length and byte stores leave the frame ready for RET.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

/-- The second insertion saves the frame and writes one new byte. -/
def secondField (x : State) : Memory :=
  placed (shifted x.mem insertSP x.regs x.fsBase) pushObject (builderSP + 5) 1

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The second checked insertion reaches the canary check through the
resolved zero shift and the two stores at count one. -/
theorem SignatureMarker.append
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
    (size : hash.length = 20) (site : SecondSite signature.length array out x) :
    ∃ stub back done, CheckedTrace permissions out stub ∧ AtShift insertSP 1 x stub ∧
      BuilderShift (insertSP - 8) (coreAMD64PrevectorInsertBase + 73)
        (pushObject + 1) (pushObject + 2) stub back ∧
      CheckedTrace permissions back done ∧ done.pc = coreAMD64PrevectorInsertBase + 85 ∧
      done.fsBase = 0x6000 ∧ done.mem = secondField x ∧
      done.regs 4 = insertSP ∧ done.regs 15 = x.regs 15 := by
  obtain ⟨stub, part, st⟩ := h.secondShift size site
  have path := site.trace.trans part
  obtain ⟨dest, source, len⟩ := st.args
  rw [site.dst] at dest source
  have saved : readLE stub.mem (insertSP - 8) 8 = coreAMD64PrevectorInsertBase + 73 := by
    rw [st.mem, shifted, Scan.read_eight]
  obtain ⟨back, reply⟩ := h.shift size path st.pc st.rsp (by decide) (readable (by decide))
    saved (by decide) (src := pushObject + 1) (dst := pushObject + 2) source dest
    (readable (by decide)) (writable (by decide) (by decide)) len
  have ex := h.start.arguments.2.1
  have code := Eval.preserve path (h.source.insertCode size) ex
  rw [← reply.mem] at code
  have count : readLE back.mem (pushObject + 28) 4 = word 1 := by
    rw [reply.mem, AtShift.frame st _ _ (separate (by decide) (by decide) (by decide))]
    exact site.count
  obtain ⟨resume, rsp, seg, kept⟩ := reply.resumed
  obtain ⟨_, done, run, pc, fs, heap, top, tail⟩ :=
    place (fs := back.fsBase) (f := back.flags) (n := 1) (r := back.regs) code ex
      ((kept 5 (by decide)).trans (st.script.trans site.dst))
      ((kept 13 (by decide)).trans (by rw [st.pos, site.dst]))
      ((kept 14 (by decide)).trans (st.ref.trans site.ref.2))
      (by decide) count (readable (by decide))
      (writable (by decide) (by decide)) (readable (by decide))
      (separate (by decide) (by decide) (by decide))
  rw [← resume] at run
  refine ⟨stub, back, done, path, st, reply, run, pc,
    fs.trans (seg.trans (st.tls.trans site.tls)), ?_, top.trans rsp,
    tail.trans ((kept 15 (by decide)).trans st.keep)⟩
  rw [heap, reply.mem, st.mem]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
