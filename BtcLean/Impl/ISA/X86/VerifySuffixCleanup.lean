import BtcLean.Impl.ISA.X86.VerifySuffixEntry

/-!
  # The verifier frame after a truncated suffix

  The interpreter returns an occupied stack to a caller that has yet
  to release it. Recover the saved caller registers, guard and return
  link from the protected reads, leaving the error slot unchanged.

  Checked claims:
  * The failed interpreter returns the full main stack to the verifier.
  * The caller can execute its destructor and still observes status 15.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Full

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open RV64.EngineWitness (separate)
open VerifyWitness (sp low)
open KeyHash (flagRegisters)
open SpendImages EvalImages
open Eval.Payload.Sequence (Mark)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {sig : List UInt8} {m : Memory} {s t : State} {h : Mark}

/-- The verifier can release the whole occupied stack with its guard,
registers and incoming link intact, retaining the interpreter's error. -/
theorem FailedPrefix.cleanup (run : FailedPrefix flags m sig s h t)
    (ctx : Context permissions m 0 sp 0x6000 (flagRegisters flags 9) 0xc0ffee)
    (link : Link permissions m sp (flagRegisters flags 9) 0x5000)
    (res : Zero permissions live live m 0 sp low 0x6000 0xc0ffee (flagRegisters flags)) :
    Cleanup permissions live coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee 0x5000
      (flagRegisters flags) t.mem ∧
    MainStack permissions live t.mem sp h.array h.count h.items ∧
    report t.mem (flagRegisters flags 9) 15 = t.mem := by
  obtain ⟨_, _, _, path, start, _, _, _, _, _, done⟩ := run
  have now := ctx.after path start.2.1
  have incoming := link.after start.2.1
  have same (a : Word) (j : Nat)
      (away : flagRegisters flags 9 ≠ 0 → DisjointRead (flagRegisters flags 9) 4 a j) :
      readLE t.mem a j = readLE (Eval.reportSuccess t.mem (flagRegisters flags 9)) a j := by
    unfold Eval.reportSuccess
    split
    · rfl
    rename_i nz
    exact ((away nz).read_store _ _).symm
  have fixed := callFixed start.1 (.inl rfl) done.effects ctx.status res.copy.depth res.frame
  have saved : Saved t.mem sp 0xc0ffee (flagRegisters flags) := by
    have keep (off : Word) (lo : 2568 ≤ off.toNat) (hi : off.toNat + 8 ≤ 2632) :
        readLE t.mem (sp + off) 8 = readLE s.mem (sp + off) 8 :=
      (same _ _ (fun nz => by simpa using (ctx.status nz).2.field off.toNat 8 hi)).trans
        (fixed off 8 (by omega) hi (.inr (by omega)) (.inr (by change 2216 ≤ off.toNat; omega)))
    simp (disch := decide) only [Saved, keep]
    exact start.2.2.1
  have keep (a : Word) (j : Nat) (safe : Protected live low sp (flagRegisters flags 9) a j) :
      readLE t.mem a j = readLE s.mem a j :=
    (same a j safe.2.2.2).trans (callRead start.1 (.inl rfl) done.effects safe)
  have release := res.release
  rw [← releaseLocation 0] at release
  have del := Eval.preserve path release.1 release.2.1
  have header := done.head
  rw [start.1.2.2.2.2.2.1] at header
  refine ⟨⟨⟨done.mapped now.text now.exec (held (by decide +kernel)), now.exec,
    held (by decide +kernel)⟩,
    ⟨done.mapped del release.2.1 release.2.2, release.2⟩,
    ctx.read, ctx.write, res.active, by decide, rfl,
    ⟨incoming.1, incoming.2.1, ?_, incoming.2.2.2⟩,
    saved, ctx.tls, ctx.away, res.key, ?_⟩,
    ⟨List.ne_nil_of_length_pos done.depth, done.fits, header, done.stored⟩,
    done.reported ?_⟩
  · exact (keep _ _ ⟨res.frame.field 2632 8 (by decide),
      separate (by decide) (by decide) (by decide), incoming.2.1⟩).trans
      incoming.2.2.1
  · exact (keep _ _ ⟨res.key, separate (by decide) (by decide) (by decide), ctx.away⟩).trans
      now.value
  intro _
  change DisjointRead (low + 16) 120 0x4000 4
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Full
