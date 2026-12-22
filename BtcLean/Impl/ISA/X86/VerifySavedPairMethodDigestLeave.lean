import BtcLean.Impl.ISA.X86.VerifySavedPairMethodMessage

/-!
  # The flagged signing epilogue after the regular digest

  The hash frame already contains the exact six saves and link.
  Its guard and the actual service response supply the remaining
  premises of the checked epilogue.

  Checked claims:
  * Neither the serializer nor the digest buffer overwrites a saved register or link.
  * The checked epilogue restores the original checker at +393.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open Core.Legacy (image)
open Eval.LegacyHash (Restored)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d s r : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {replies : Fin 3 → Memory}

/-- The complete writer and digest service responses retain all six
callee saves and the original link above the hash locals. -/
theorem MethodDecision.savedWords
    (decision : MethodDecision flags tx i coin hash signature key ptr address method
      origin target u t d)
    (changes : DigestChanges d.mem r.mem) :
    readLE r.mem (hashSP + 744) 8 = t.regs 3 ∧ readLE r.mem (hashSP + 752) 8 = t.regs 5 ∧
      readLE r.mem (hashSP + 760) 8 = t.regs 12 ∧ readLE r.mem (hashSP + 768) 8 = t.regs 13 ∧
      readLE r.mem (hashSP + 776) 8 = t.regs 14 ∧ readLE r.mem (hashSP + 784) 8 = t.regs 15 ∧
      readLE r.mem (hashSP + 792) 8 = readLE t.mem (hashSP + 792) 8 := by
  have low : DisjointRead (scratchAt (countLink true)) 4944 (hashSP + 744) 56 :=
    separate (by decide) (by decide) (by decide)
  have result : DisjointRead digestBuffer 32 (hashSP + 744) 56 :=
    separate (by decide) (by decide) (by decide)
  have same (j : Nat) (bound : j + 8 ≤ 56) :=
    changes _ _ (low.field j 8 bound) (result.field j 8 bound)
  obtain ⟨bx, bp, s12, s13, s14, s15⟩ := decision.choice.saves
  exact ⟨(same 0 (by decide)).trans bx, (same 8 (by decide)).trans bp,
    (same 16 (by decide)).trans s12, (same 24 (by decide)).trans s13,
    (same 32 (by decide)).trans s14, (same 40 (by decide)).trans s15,
    (same 48 (by decide)).trans (decision.choice.frame _ _
      (separate (by decide) (by decide) (by decide)))⟩

/-- The measured epilogue restores RAX to the result buffer,
all saved registers to their entry values and the caller's stack. -/
theorem MethodDecision.leave
    (h : ModeDigestWritten method tx i coin hash signature s r replies)
    (decision : MethodDecision flags tx i coin hash signature key ptr address method
      origin target u t d)
    (changes : DigestChanges d.mem r.mem) :
    ∃ out, Restored permissions t r out ∧ out.mem = r.mem ∧
      out.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
      out.regs 0 = digestBuffer ∧ out.regs 4 = checkerSP - 16 := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, reached⟩ := decision.entry.reached.path
  have top : t.regs 4 = hashSP + 792 := reached.call.stack.1
  have arg : t.regs 7 = digestBuffer := reached.call.buffers.1
  obtain ⟨bx, bp, s12, s13, s14, s15, savedLink⟩ := decision.savedWords changes
  have link : readLE r.mem (hashSP + 792) 8 = readLE t.mem (t.regs 4) 8 := by
    rw [top, savedLink]
  have site := link.trans reached.call.stack.2.1
  obtain ⟨sp, _, _, tls, df⟩ := h.regs
  obtain ⟨last, out, path, ret, step, pc, mem, fs, rsp, ax, rb, rp, x, y, z, w, _⟩ :=
    Eval.LegacyHash.leave (f := r.flags) (fs := r.fsBase) h.source.text.1 h.source.text.2 sp
      (readable (by decide)) (by rw [tls]; exact readable (by decide))
      (by rw [tls]; exact h.source.guard) (by rw [site]; decide)
  rw [← h.pc] at path
  have result := ax.trans h.source.flags.2.2.2.1
  have dir := (CheckedTrace.direction (path.tail step)).trans df
  exact ⟨out, ⟨⟨last, out, path, ret, step, rfl⟩, pc.trans link, result.trans arg.symm,
    by rw [top, rsp]; rfl, ⟨rb.trans bx, rp.trans bp, x.trans s12, y.trans s13, z.trans s14,
      w.trans s15⟩, ⟨(fs.trans tls).trans reached.args.2.2.2.1.symm,
        dir.trans reached.args.2.2.2.2.symm⟩⟩, mem, pc.trans site, result, rsp⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
