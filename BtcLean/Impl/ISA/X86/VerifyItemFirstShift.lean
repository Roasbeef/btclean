import BtcLean.Impl.ISA.X86.VerifyItemFirstInsert
import BtcLean.Impl.ISA.X86.VerifyUnlockSigResume
import BtcLean.Impl.ISA.X86.VerifySavedPairFirstShift

/-!
  # The marker insertion uses the actual empty suffix shift with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The checked insertion reaches the zero-length service request.
  * The saved stack and link return to the original builder.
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

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The initially empty script reaches the zero-count transfer with
the original signature marker and the concrete loader slot. -/
theorem ItemSignatureInsert.shift
    (h : ItemSignatureInsert hash signature key array ptr address s t z)
    (size : hash.length = 20) :
    ∃ stub, CheckedTrace permissions z stub ∧ AtShift insertSP 0 z stub ∧
      Memmove.Resolved permissions 0 move stub.mem := by
  have dst := h.called.args.1.trans h.start.path.args.1
  have fs := h.called.tls.trans h.start.path.tls
  obtain ⟨stub, path, st⟩ := request (sp := insertSP) (p := permissions) (n := 0) h.image
    (executable (by decide) (by decide +kernel)) h.called.pc h.called.top
    (writable (by decide) (by decide)) (writable (by decide) (by decide))
    (by rw [h.called.args.2.1, h.called.args.1, show word 0 = 0 from rfl, VectorFrame.addZero])
    (by decide) h.empty (by rw [dst]; exact readable (by decide))
    (by rw [fs]; exact readable (by decide))
    (by rw [dst]; exact separate (by decide) (by decide) (by decide))
    (by rw [fs]; exact separate (by decide) (by decide) (by decide))
  have src : Source hash stub.mem := h.source.after fun a n external =>
    AtShift.frame st _ _ (external.2.storeField 3728 64 (by decide))
  exact ⟨stub, path, st, src.memmove size⟩

/-- The matched execution takes the actual stub to the concrete
service and returns with the input memory unchanged. -/
theorem ItemSignatureInsert.emptyShift
    (h : ItemSignatureInsert hash signature key array ptr address s t z)
    (path : CheckedTrace permissions z stub) (st : AtShift insertSP 0 z stub)
    (resolved : Memmove.Resolved permissions 0 move stub.mem) :
    ∃ back, EmptyShift stub back := by
  obtain ⟨image, ex, addr, value, low⟩ := resolved
  have jump := Memmove.arrives (r := stub.regs) (fs := stub.fsBase) (f := stub.flags)
    image ex addr value low
  rw [VectorFrame.zeroAdd, ← st.pc] at jump
  obtain ⟨dst, src, len⟩ := st.args
  have obj := h.called.args.1.trans h.start.path.args.1
  obtain ⟨reply, moved, same, df⟩ := zeroCopy { stub with pc := move } rfl len
  refine ⟨_, jump, low, ?_, ?_, ?_, by decide, ⟨len, ?_, ?_⟩,
    path.direction.trans h.direction, reply, moved, same, df⟩
  · rw [st.rsp]
    decide
  · rw [st.rsp]
    exact readable (by decide)
  · rw [st.rsp, st.mem, shifted, Scan.read_eight]
  · rw [src, obj]
    exact readable (by decide)
  · rw [dst, obj]
    exact writable (by decide) (by decide)

/-- The checked move, its reply and the two stores leave five words
ready to restore and R15 unchanged. -/
theorem ItemSignatureInsert.store
    (h : ItemSignatureInsert hash signature key array ptr address s t z)
    (path : CheckedTrace permissions z stub) (st : AtShift insertSP 0 z stub)
    (reply : EmptyShift stub back) :
    ∃ done, CheckedTrace permissions back done ∧
      done.pc = coreAMD64PrevectorInsertBase + 85 ∧ done.fsBase = z.fsBase ∧
      done.mem = inserted z ∧ done.regs 4 = insertSP ∧ done.regs 15 = z.regs 15 := by
  obtain ⟨_, ex, dst, _, read, write, byte, _⟩ := h.arguments
  obtain ⟨pc, top, fs, kept, _⟩ := reply.moved.1
  have code := Eval.preserve path h.image ex
  have count : readLE back.mem (z.regs 7 + 28) 4 = word 0 := by
    rw [reply.mem, AtShift.frame st _ _ (by
      rw [dst]; exact separate (by decide) (by decide) (by decide))]
    exact h.empty
  have apart : DisjointRead (z.regs 7 + 28) 4 (z.regs 2) 1 := by
    rw [dst, h.called.args.2.2, markerOffset]
    split_ifs <;> exact separate (by decide) (by decide) (by decide)
  obtain ⟨_, done, run, stop, seg, heap, sp', last⟩ :=
    place (fs := back.fsBase) (f := back.flags) (n := 0)
      (r := back.regs) (m := back.mem) (by rw [reply.mem]; exact code) ex
      ((kept 5 (by decide)).trans st.script) ((kept 13 (by decide)).trans st.pos)
      ((kept 14 (by decide)).trans st.ref) (by decide) count
      (read.field 28 4 (by decide)) write byte apart
  have here : back.pc = coreAMD64PrevectorInsertBase + 73 := pc.trans reply.saved
  rw [← here] at run
  refine ⟨done, run, stop, seg.trans (fs.trans st.tls), ?_, sp'.trans (top.trans ?_),
    last.trans ((kept 15 (by decide)).trans st.keep)⟩
  · rw [heap, reply.mem, st.mem, dst]
    rfl
  change stub.regs 4 + 8 = insertSP
  rw [st.rsp, BitVec.sub_add_cancel]

/-- The canary agrees with the reloaded thread guard. The original
nested link is unchanged and is canonical for all three prefixes. -/
theorem ItemSignatureInsert.links
    (h : ItemSignatureInsert hash signature key array ptr address s t z)
    (st : AtShift insertSP 0 z stub) :
    readLE (inserted z) (insertSP + 8) 8 = readLE (inserted z) (z.fsBase + 40) 8 ∧
      readLE (inserted z) (insertSP + 56) 8 =
        coreAMD64BuildSignatureScriptBase + continuation signature.length ∧
      (readLE (inserted z) (insertSP + 56) 8).toNat < 2 ^ 47 := by
  have link : readLE (inserted z) (insertSP + 56) 8 =
      coreAMD64BuildSignatureScriptBase + continuation signature.length := by
    rw [inserted_kept st _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
    exact (show insertSP + 56 = z.regs 4 from h.called.top.symm).symm ▸ h.called.link
  refine ⟨?_, link, ?_⟩
  · rw [(inserted_saved z).1, h.called.tls, h.start.path.tls,
      inserted_kept st _ _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
  rw [link, continuation]
  split_ifs <;> decide

/-- The linked epilogue succeeds on the measured original frame and
returns to the actual CScript builder for every allowed prefix width. -/
theorem ItemSignatureInsert.resume
    (h : ItemSignatureInsert hash signature key array ptr address s t z)
    (size : hash.length = 20) :
    ∃ out, InsertReturn signature.length z out := by
  obtain ⟨stub, path, point, resolved⟩ := h.shift size
  obtain ⟨back, reply⟩ := h.emptyShift path point resolved
  obtain ⟨done, run, pc, fs, heap, top, tail⟩ := h.store path point reply
  obtain ⟨guard, link, valid⟩ := h.links point
  have ex := h.arguments.2.1
  have code := Eval.preserve path h.image ex
  rw [← reply.mem] at code
  have ret := Eval.InlineInsert.finish (fs := done.fsBase) (f := done.flags)
    (Eval.preserve run code ex) ex top (readable (by decide))
    (by rw [fs, h.called.tls, h.start.path.tls]; exact readable (by decide))
    (by rw [fs, heap]; exact guard) (by rw [heap]; exact valid)
  rw [← pc] at ret
  obtain ⟨before, out, steps, decoded, jump, target, mem, tls, rsp, bx, bp, a, b, c, last, _⟩ :=
    Returns.prepend run ret
  have trace : CheckedTrace permissions back out := steps.tail jump
  rw [heap] at target mem bx bp a b c
  obtain ⟨_, rb, rp, ra, rd, rc⟩ := inserted_saved z
  refine ⟨out, ⟨stub, back, path, point, reply, ⟨before, out, steps, decoded, jump, rfl⟩⟩,
    target.trans link, tls.trans fs, rsp, ?_, mem, trace.direction.trans reply.direction⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx.trans rb
  · exact bp.trans rp
  · exact a.trans ra
  · exact b.trans rd
  · exact c.trans rc
  · exact last.trans tail

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
