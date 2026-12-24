import BtcLean.Impl.ISA.X86.VerifyItemHeaderStart
import BtcLean.Impl.ISA.X86.VerifyUnlockSigMedium
import BtcLean.Impl.ISA.X86.VerifySavedPairHeaderMedium

/-!
  # The PUSHDATA1 length after the measured marker with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * Both stored bytes decode to the original marker and payload length.
  * The measured insertion returns to the common payload setup.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

variable {n : Nat} {link slot src dst : Word}

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The second checked insertion reaches the canary check through the
resolved zero shift and the two stores at count one. -/
theorem ItemSignatureMarker.append
    (h : ItemSignatureMarker hash signature key array ptr address s t z out)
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

/-- For lengths 76 through 255 the completed inline script consists of
OP_PUSHDATA1 followed by the unsigned signature length. -/
theorem ItemSignatureMarker.mediumBytes
    (h : ItemSignatureMarker hash signature key array ptr address s t z out)
    (site : SecondSite signature.length array out x) (st : AtShift insertSP 1 x stub)
    (lo : 75 < signature.length) (hi : signature.length ≤ 255) :
    HeaderBytes (secondField x) signature := by
  have bytes : Spend.signatureHeader signature = [76, UInt8.ofNat signature.length] := by
    rw [Spend.signatureHeader_eq (by omega), ite_eq_right (by omega), ite_eq_left hi]
  have first := h.first
  rw [bytes, List.head?_cons, Option.some.injEq] at first
  obtain ⟨count, marker, len⟩ := site.stored st
  rw [HeaderBytes, bytes]
  refine ⟨count, ⟨rfl, by simp, ?_⟩⟩
  intro i small
  have cases : i = 0 ∨ i = 1 := by simp at small; omega
  rcases cases with rfl | rfl
  · exact marker.trans (congrArg UInt8.toBitVec first).symm
  exact len

/-- The middle lengths execute the second insertion through its
checked return and jump to +90 with the measured complete header. -/
theorem ItemSignatureMarker.medium
    (h : ItemSignatureMarker hash signature key array ptr address s t z out)
    (size : hash.length = 20) (lo : 75 < signature.length) (hi : signature.length ≤ 255) :
    ∃ y, BeforePayload signature array out y := by
  obtain ⟨x, site⟩ := h.second lo hi
  obtain ⟨stub, back, done, path, st, reply, run, pc, fs, heap, top, _⟩ := h.append size site
  obtain ⟨guard, link⟩ := site.links st
  have ex := h.start.arguments.2.1
  have code := Eval.preserve path (h.source.insertCode size) ex
  have builder := Eval.preserve path h.image h.start.start.exec
  rw [← reply.mem] at code builder
  have ret := Eval.InlineInsert.finish (fs := done.fsBase) (f := done.flags)
    (Eval.preserve run code ex) ex top (readable (by decide))
    (by rw [fs]; exact readable (by decide))
    (by rw [fs, heap]; exact guard) (by rw [heap, link]; decide)
  rw [← pc] at ret
  obtain ⟨before, mid, steps, decoded, jump, target, mem, tls, rsp, bx, bp, _⟩ :=
    Returns.prepend run ret
  have trace : CheckedTrace permissions back mid := steps.tail jump
  rw [heap] at target mem bx bp
  have here := target.trans link
  obtain ⟨_, y, branch, next, seg, state, same⟩ :=
    secondJump (r := mid.regs) (f := mid.flags) (fs := mid.fsBase)
      (Eval.preserve trace builder h.start.start.exec) h.start.start.exec
  rw [← here] at branch
  have last : CheckedTrace permissions mid y := branch
  obtain ⟨_, rb, rp, _⟩ := secondField_saved x
  refine ⟨y, ?_, next, seg.trans (tls.trans fs), ?_, ?_, ?_, ?_,
    last.direction.trans (trace.direction.trans reply.direction)⟩
  · rw [HeaderPath, ite_eq_right (by omega), ite_eq_left hi]
    exact ⟨stub, back, mid, path, reply, ⟨before, mid, steps, decoded, jump, rfl⟩, here, last⟩
  · rw [same]
    exact rsp
  · rw [same, bx, bp, rb, rp]
    exact site.args
  · rw [state, mem]
    exact site.frame st
  rw [state, mem]
  exact h.mediumBytes site st lo hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
