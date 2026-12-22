import BtcLean.Impl.ISA.RV64.VerifyKeyHashFreePattern

/-!
  # The RV64 check after signature pattern cleanup

  The prevector length measured after FindAndDelete controls whether
  the caller releases its temporary buffer. Both outcomes rejoin with
  the real checker pointer and the original signature and key vectors.

  Checked claims:
  * Deleted.cleanup takes the original pair to the encoding site.
  * A release is performed precisely for an external signature object.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

/-- The pattern's actual storage selects the path. The inline case
uses only checked instructions and the external case also frees the
specific allocation supplied by the signature builder. -/
structure Cleaned (array data : Word) (n : Nat) (s t : State) (bits : Word := 0) : Prop where
  /-- The data location determines the exact control path. -/
  path : if n ≤ 28 then data = pushObject ∧ CheckedTrace permissions s t
    else data = signatureBuffer ∧ ∃ a, CheckedTrace permissions s a ∧ ReleasedPattern a t
  /-- The two paths resume at the first encoding call site. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 484
  /-- Both vector arguments, checker and clear flags are available. -/
  live : CheckLive array t.regs bits
  /-- Both fixed registers are preserved across cleanup. -/
  globals : GlobalRegs s.regs t.regs
  /-- The visible client memory is unchanged by the scoped release. -/
  mem : t.mem = s.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- With CONST_SCRIPTCODE clear, both storage branches preserve the flags. -/
theorem Deleted.cleanupWith {bits : Word}
    (h : Deleted hash signature s t)
    (call : AtDelete array out s bits) (clear : (bits >>> 16) &&& 1 = 0)
    (pat : PatternAt s.mem data (Script.pushEncoding signature).length)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ u, Cleaned array data (Script.pushEncoding signature).length t u bits := by
  have code := h.image.mapped size (imageIndex coreRV64EvalCheckSigBase) rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  have pattern := h.pattern pat
  obtain ⟨a, start, pc, live, count, fixed, mem⟩ :=
    releaseTest code ex (call.live.restored h.restored) h.count pattern
  rw [← h.pc] at start
  obtain ⟨_, _, _, addr, ptr⟩ := pattern
  obtain ⟨num, small⟩ := Spend.keyHashDeletion_count size bound
  unfold patternData at addr
  by_cases short : (Script.pushEncoding signature).length ≤ 28
  · rw [ite_eq_left short] at pc addr
    obtain ⟨u, path, last, regs, kept, same⟩ :=
      inlineNextWith clear (start.mapped code ex.2) ex live count small
    rw [← pc] at path
    refine ⟨u, ?_, last, regs, fixed.trans kept, same.trans mem⟩
    rw [ite_eq_left short]
    exact ⟨addr, start.trans path⟩
  rw [ite_eq_right short] at pc addr
  have ne : signature ≠ hash := by
    rintro rfl
    rw [patternSame size] at short
    contradiction
  rw [num, ite_eq_right ne] at count
  obtain ⟨u, released, last, regs, kept, same⟩ := freePattern pc live count
    (mem.symm ▸ ptr (by omega)) (h.image.trace start) size
  refine ⟨u, ?_, last, regs, fixed.trans kept, same.trans mem⟩
  rw [ite_eq_right short]
  exact ⟨addr, a, start, released⟩

/-- The stored signature length determines exactly when the caller
frees the temporary buffer. Both outcomes reach the encoding checks. -/
theorem Deleted.cleanup (h : Deleted hash signature s t) (call : AtDelete array out s)
    (pat : PatternAt s.mem data (Script.pushEncoding signature).length)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ u, Cleaned array data (Script.pushEncoding signature).length t u := by
  exact h.cleanupWith call (by decide) pat size bound

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
