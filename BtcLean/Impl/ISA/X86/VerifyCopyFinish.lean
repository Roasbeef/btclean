import BtcLean.Impl.ISA.X86.VerifyCopyPair

/-!
  # The copied byte after the second x86-64 allocation

  The callee-saved registers identify both vector headers after the
  runtime returns. The checked SIMD stores and one-byte copy write
  only the fresh header and its payload.

  Checked claims:
  * The copied byte equals the original element's byte.
  * The verifier retains the original item, saved bounds, flag bit
    and all protected caller reads above its spill area.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {base sp buf src dst ptr : Word}
  {s call back : State} {m heap : Memory}

/-- The original byte still occupies the same location after the
allocations, spills and writes to the copied vector. -/
theorem CopyFields.byte (h : CopyFields live sp buf src m heap)
    (env : CopyResources p live base sp buf src) : heap buf = m buf := by
  have gap := stackPrefix (env.byte.apart env.frame).flip (size := 1920) (by decide)
  simpa only [Tokenizer.word, BitVec.add_zero] using
    h.2.2.2.byte (payloadSpan live buf src) gap (i := 0) (by decide)

/-- With the new byte allocation the verifier performs the one-byte
copy, reaching the installation path with both items intact. -/
theorem finishCopyByte (env : CopyResources p live base sp buf src)
    (mapped : Mapped base verdictCode s.mem)
    (item : Output.Header s.mem src buf (buf + 1) (buf + 1))
    (vec : StackMove.Allocation (sourceLive live buf src) p dst)
    (pending : CopyPending p live base sp buf src dst s call)
    (reply : GetOp.Resumes (betweenCalls (vectorLive live buf src dst) sp) call back)
    (alloc : Number.Allocation (vectorLive live buf src dst) p (back.regs 0)) :
    CheckedArrives p back (fun u =>
      u.pc = base + 1637 ∧ u.fsBase = s.fsBase ∧ Live sp (s.regs 15) u.regs ∧
      u.regs 14 = dst ∧ CopyFields live sp buf src s.mem u.mem ∧
      Output.Header u.mem dst (back.regs 0) (back.regs 0 + 1) (back.regs 0 + 1) ∧
      u.mem (back.regs 0) = s.mem buf) := by
  obtain ⟨pc, rs, f, out, fs⟩ := back
  obtain ⟨⟨_, _, _, top, _, _, ra, _⟩, tls, bp, err, old, dest, vecPtr, length, _, fields⟩ :=
    pending
  have ret := reply.1.trans ra
  dsimp only at ret alloc ⊢
  subst pc
  have restore := reply.2.2.2.1
  have current : CopyFields live sp buf src s.mem out :=
    fields.after env.frame (fun _ _ h away =>
      afterCopyCall reply _ _ (h.mono (fun _ v => .inl v)) away)
  have stack : rs 4 = sp + 1872 := by
    have h := reply.2.1
    rw [top, BitVec.add_assoc] at h
    exact h
  have srcEq : rs 3 = src := (restore 3 (by decide)).trans old
  have dstEq : rs 13 = dst := (restore 13 (by decide)).trans dest
  have args : rs 15 = s.regs 15 := (restore 15 (by decide)).trans err
  have ptr : rs 14 = dst := (restore 14 (by decide)).trans vecPtr
  have prior : Span (sourceLive live buf src) sp 2632 := sourceSpan env.frame
  have separate := alloc.apart (elementSpan (live := sourceLive live buf src) vec)
  have payload := payloadSpan live buf src
  have untouched := alloc.apart (payload.mono (fun _ x => .inl x))
  have before := current.source env item
  obtain ⟨valid, u, path, destPC, thread, regs, dstReg, filled⟩ :=
    copySingle (f := f) (fs := fs) (buf := buf)
      (current.mapped env env.body env.ex mapped) env.read stack
      ((restore 5 (by decide)).trans bp) ((restore 12 (by decide)).trans length)
      dstEq ptr rfl (by rw [srcEq]; exact env.item.1.2.1) vec.2.1
      env.byte.1.2.1 alloc.2.1 untouched (by rw [srcEq]; exact vec.apart (elementSpan env.item))
      separate (vec.apart prior) (alloc.apart (prior.mono (fun _ h => .inl h)))
      (by rw [srcEq]; exact before.1) (by rw [srcEq]; exact before.2.1)
      (by rw [srcEq]; exact current.1) env.ex
  have init := prepareCopy_frame out dst (rs 0)
  refine ⟨valid, u, path, destPC, thread.trans (reply.2.2.1.trans tls),
    by rwa [← args], dstReg, current.after env.frame ?_, filled.1, ?_⟩
  · intro a k span _
    have gap := vec.apart span
    exact (filled.read gap (alloc.apart (span.mono (fun _ h => .inl h)))).trans
      (init _ _ gap)
  · obtain ⟨_, _, copy, frame⟩ := filled
    have val := (frame.byte separate.flip (i := 0) (by decide)).trans
      ((copy.2 0 (by decide)).trans (init.byte (vec.apart payload) (by decide)))
    simp only [Tokenizer.word, BitVec.add_zero] at val
    exact val.trans (current.byte env)

end BtcLean.Impl.ISA.X86.Verify
