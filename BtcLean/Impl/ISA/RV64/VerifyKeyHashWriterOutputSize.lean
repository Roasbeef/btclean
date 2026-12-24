import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterLockingSource

/-!
  # The external script length at the RV64 output writer

  The linked size load follows the amount reply. The external
  prevector bias selects the subtraction before WriteCompactSize.

  Checked claims:
  * The load and narrowing sequence pass the complete script length.
  * The nested helper enters with the current receiver and its own link.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes script : List UInt8}
  {entry : State} {p : Word} {x : TxOut}
open BtcLean.Serialize
variable {ptr : Word} {n : Nat} {code : List UInt8}


/-- A read-only block that preserves the ABI registers leaves the
active output writer and its SHA receiver intact. -/
theorem OutputWork.same (h : OutputWork entry p bytes s)
    (kept : ParserKept s.regs t.regs) (mem : t.mem = s.mem) : OutputWork entry p bytes t := by
  exact h.advance kept (by rw [mem]; exact fun _ _ _ _ => rfl) (by rw [mem]; exact h.stream)

private theorem unchanged {j d : Nat} {value : Word} (ne : j ≠ d) :
    put r d value j = r j := by simp [put_apply, ne]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked output writer calls the checked CompactSize writer
on the script length, with a return link immediately after the call. -/
theorem OutputWork.sizeCall (h : OutputWork entry p bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (pc : s.pc = coreRV64OutputWriterBase + 42)
    (source : LockingSource s.mem p ptr code) (fits : bytes.length + 5 < 2 ^ 64) :
    CheckedArrives permissions s fun t =>
      OutputWork entry p bytes t ∧
      CompactEntry bytes code.length (coreRV64OutputWriterBase + 66) t true := by
  obtain ⟨mapped, ex⟩ := outputText (h.changes.writes.image image) size
  obtain ⟨load, large, sub, low⟩ := lockingWidth source.bound
  obtain ⟨top, obj, ctx, _⟩ := h.regs
  conv => lhs; rw [show s = ⟨coreRV64OutputWriterBase + 42, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [obj]
  refine ⟨source.width, ?_⟩
  rw [source.biased, load, ite_eq_right (by simpa using large)]
  rv_window mapped ex
  rw [sub, low, ctx]
  refine ⟨_, .refl, h.same ?_ rfl, rfl, top, ⟨rfl, by decide, ex.2.field 66 2 (by decide)⟩,
    ⟨rfl, rfl⟩, by have := source.bound; omega, h.stream, fits, h.changes.writes.guard guard⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
