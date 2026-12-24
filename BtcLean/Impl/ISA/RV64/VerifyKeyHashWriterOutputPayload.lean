import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputSize

/-!
  # The RV64 output writer's optional SHA call

  The checked call to WriteCompactSize returns to a fresh load.
  A zero-length script branches directly to the guard check.
  Nonempty scripts use the actual external pointer for Write.

  Checked claims:
  * The size reload reaches the guard or the exact script request.
  * The jump after a payload reply rejoins the same guard.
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


private theorem unchanged {j d : Nat} {value : Word} (ne : j ≠ d) :
    put r d value j = r j := by simp [put_apply, ne]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Reloading the size at the nested return skips the payload exactly
for an empty script. Otherwise the checked call submits all its bytes. -/
theorem OutputWork.payload (h : OutputWork entry p bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64OutputWriterBase + 66)
    (source : LockingSource s.mem p ptr code) (fits : bytes.length + code.length < 2 ^ 64) :
    CheckedArrives permissions s fun t =>
      OutputWork entry p bytes t ∧
      if code = [] then t.pc = coreRV64OutputWriterBase + 76
      else Request bytes code (coreRV64OutputWriterBase + 116) t := by
  obtain ⟨mapped, ex⟩ := outputText (h.changes.writes.image image) size
  obtain ⟨load, large, sub, low⟩ := lockingWidth source.bound
  obtain ⟨_, obj, ctx, _⟩ := h.regs
  have len : (word code.length).toNat = code.length :=
    Nat.mod_eq_of_lt (by have := source.bound; omega)
  conv => lhs; rw [show s = ⟨coreRV64OutputWriterBase + 66, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [obj]
  refine ⟨source.width, ?_⟩
  rw [source.biased, load, ite_eq_left (by simpa using large)]
  rv_window mapped ex
  rw [sub]
  by_cases empty : code = []
  · have zero : word code.length = 0 := by rw [empty]; rfl
    rw [ite_eq_left (by simp [zero])]
    refine ⟨_, .refl, h.same ?_ rfl, by rw [ite_eq_left empty]; rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [unchanged]
  have nz : word code.length ≠ 0 := by
    intro eq
    rw [eq] at len
    exact empty (List.length_eq_zero_iff.mp len.symm)
  rw [ite_eq_right (by simpa using nz)]
  rv_window mapped ex
  rw [obj, ctx, low]
  have submit {t : State} (live : OutputWork entry p bytes t) (mem : t.mem = s.mem)
      (pc : t.pc = coreRV64Sha256WriteBase) (link : t.regs 1 = coreRV64OutputWriterBase + 116)
      (receiver : t.regs 10 = context) (addr : t.regs 11 = ptr)
      (width : t.regs 12 = word code.length) :
      OutputWork entry p bytes t ∧ Request bytes code (coreRV64OutputWriterBase + 116) t := by
    exact ⟨live, live.request image size pc link ⟨by decide, ex.2.field 116 2 (by decide)⟩
      receiver addr (by rw [width, len]) fits source.readable source.outside source.above
      (by rw [mem, width]; exact source.payload)⟩
  refine ⟨source.address, _, .refl, ?_⟩
  simp only [ite_eq_right empty]
  refine submit (h.same ?_ rfl) rfl rfl rfl rfl source.pointer rfl
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

/-- The unconditional jump after Write returns to the same guard
as the branch for an empty payload. -/
theorem OutputWork.afterPayload (h : OutputWork entry p bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64OutputWriterBase + 116) :
    CheckedArrives permissions s fun t =>
      OutputWork entry p bytes t ∧ t.pc = coreRV64OutputWriterBase + 76 := by
  obtain ⟨mapped, ex⟩ := outputText (h.changes.writes.image image) size
  conv => lhs; rw [show s = ⟨coreRV64OutputWriterBase + 116, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  refine ⟨_, .refl, h.same ?_ rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
