import BtcLean.Impl.ISA.X86.EvalSuffixReport

/-!
  # The sized delete after a failed GetOp

  A temporary retained from earlier pushes reaches the linked delete
  call. The amount released is its allocation capacity even though
  the failed read has just reset its length.

  Checked claims:
  * The request contains the actual address, capacity and return link.
  * The reply preserves the protected memory outside the pushed link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (deletePC)
open Truncated (writeError writeError_read)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap : Memory}
  {base sp low fs err canary ret data stop buf last : Word} {k cap : Nat}
  {response : State → Option State} {t : State}

/-- The failed AL test reaches the delete request for the nonnull reader.
Its reply returns to the guard check with zero in the result register
and all protected bytes outside the pushed link intact. -/
theorem releaseFailed {protect : Word → Prop}
    (env : Inputs p live m r base sp low fs err canary data k)
    (exit : ExitFrame p heap base sp fs ret err r)
    (mapped : Mapped base coreAMD64EvalScript t.mem)
    (del : Mapped (deletePC (base + 0xd3b0)) coreAMD64SizedDelete t.mem)
    (site : t.pc = base + 533) (tls : t.fsBase = fs)
    (regs : Live sp (r 6) t.regs) (failed : t.regs 0 = 0)
    (slot : readLE t.mem (sp + 152#64) 8 = err)
    (alt : readLE t.mem (sp + 320#64) 8 = 0) (endAlt : readLE t.mem (sp + 328#64) 8 = 0)
    (vector : Output.Header t.mem (sp + 288#64) buf last (buf + word cap))
    (nz : buf ≠ 0) (runtime : Releases p protect response base sp buf cap t) :
    ∃ back, ViaDelete p protect response base sp buf cap t back ∧
      back.pc = base + 1438 ∧ back.fsBase = fs ∧ back.regs 5 = sp + 1840 ∧ back.regs 14 = 0 ∧
      Heap.Preserved protect (sp - 8) 8 (writeError t.mem err) back.mem := by
  obtain ⟨loc, rs, flags, out, seg⟩ := t
  dsimp only at site tls regs failed alt endAlt slot vector mapped del
  subst loc seg
  obtain ⟨_, ⟨pc, next, g, mem, thread⟩, path, dest, key, top, bp, first, lastAlt, no, same⟩ :=
    reportFailure (f := flags) (fs := fs) mapped exit.exec exit.access regs.1 regs.2.1
      failed slot alt endAlt exit.out
  dsimp only at dest key top bp first lastAlt no same
  subst pc thread mem
  have ptr := (writeError_read (m := out) (fun nz => (exit.out nz).2.field 288 8
    (by decide))).trans vector.1
  have endAt := vector.2.2
  rw [BitVec.add_assoc] at endAt
  have limit := (writeError_read (m := out) (fun nz => (exit.out nz).2.field 304 8
    (by decide))).trans endAt
  have code := region_mapped (preserve path mapped exit.exec) 0 2048
  have fetch := region_span exit.exec (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at code fetch
  have read : UserSpan p.readable (sp - 8) 8 := by
    rw [linkAt env.copy.depth]
    exact env.copy.read.field 112 8 (by decide)
  have write : UserSpan p.writable (sp - 8) 8 := by
    rw [linkAt env.copy.depth]
    exact env.copy.write.field 112 8 (by decide)
  have align : (sp - 8).toNat % 16 = 8 := by
    have aligned := env.copy.aligned
    rw [linkAt env.copy.depth, BitVec.toNat_add]
    change ((low + 16).toNat + 112) % 2 ^ 64 % 16 = 8
    omega
  have target : (base + 0x2d4540).toNat < 2 ^ 47 := by
    rw [deleteAddress, ← BitVec.add_zero (deletePC _)]
    exact (env.release.2.2.2 0 (by decide +kernel)).1
  obtain ⟨_, request, run, addr, seg, rsp, saved, answer, arg, size, store⟩ :=
    Excess.call (f := g) (fs := fs) code exit.access write top bp first lastAlt no ptr limit
      nz target fetch
  have link : readLE request.mem (sp - 8) 8 = base + 1438 := by rw [store, Scan.read_eight]
  have steps := path.trans run
  have ask : Request p base sp buf cap ⟨base + 533, rs, flags, out, fs⟩ request :=
    ⟨steps, addr, by rw [addr]; exact preserve steps del env.release.2.2,
      by rw [addr]; exact env.release.2.2, rsp, align, read, link,
      (fetch.2 1438 (by decide +kernel)).1, arg, nz, size⟩
  obtain ⟨back, reply, resume⟩ := runtime request ask
  refine ⟨back, ⟨request, ask, reply, resume⟩, ?_, resume.2.2.1.trans seg,
    (resume.2.2.2.1 5 (by decide)).trans saved,
    (resume.2.2.2.1 14 (by decide)).trans answer, ?_⟩
  · rw [resume.1, rsp, link]
  intro a j span gap
  rw [resume.2.2.2.2.read span, store, gap.read_store]

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
