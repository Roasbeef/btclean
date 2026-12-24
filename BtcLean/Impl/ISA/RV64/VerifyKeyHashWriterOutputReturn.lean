import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputPayload

/-!
  # The RV64 output writer returns to its loop

  The last payload write and the empty script branch meet at the
  saved process guard. All three restored registers matter to the
  next count comparison and the following row selection.

  Checked claims:
  * The guard succeeds after every valid sequence of replies.
  * The actual saved link and all nonvolatile registers are restored.
  * Both the +1168 and +1214 caller links lead to their respective sites.
  * No byte of the buffered stream changes on return.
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


/-- An output writer return restores the loop's frame and cursor
and leaves the indicated stream in the SHA receiver. -/
structure OutputPost (entry : State) (bytes : List UInt8) (s : State) : Prop where
  /-- Control reaches the actual loop comparison. -/
  pc : s.pc = coreRV64SignatureHashBase + 1168
  /-- The outer registers including both cursors are unchanged. -/
  kept : ParserKept entry.regs s.regs
  /-- The output frame and receiver bound all local writes. -/
  changes : Changes entry.mem s.mem
  /-- The receiver contains the new signing prefix. -/
  stream : Core.Sha.Buffered s.mem context bytes

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The common output epilogue compares the guard, restores the
link and registers and returns with the same completed stream. -/
theorem OutputWork.finishAt (substituted : Bool) (h : OutputWork entry p bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (initial : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (stack : entry.regs 2 = hashFrame)
    (ret : entry.regs 1 = coreRV64SignatureHashBase + (if substituted then 1214 else 1168))
    (pc : s.pc = coreRV64OutputWriterBase + 76) :
    CheckedArrives permissions s fun t =>
      t.pc = coreRV64SignatureHashBase + (if substituted then 1214 else 1168) ∧
      ParserKept entry.regs t.regs ∧ Changes entry.mem t.mem ∧
      Core.Sha.Buffered t.mem context bytes := by
  obtain ⟨mapped, ex⟩ := outputText (h.changes.writes.image image) size
  obtain ⟨top, _, _, ptr⟩ := h.regs
  obtain ⟨link, s0, s1, s2, canary⟩ := h.saved
  have guard := h.changes.writes.guard initial
  have kept := h.held
  conv => lhs; rw [show s = ⟨coreRV64OutputWriterBase + 76, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [top, ptr, canary, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [top]
  iterate 4 refine ⟨access (by decide), ?_⟩
  rw [link, s0, s1, s2, ret]
  refine ⟨_, .refl, ?_, ?_, h.changes, h.stream⟩
  · cases substituted <;> rfl
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rest
  · exact stack.symm
  · exact kept 3 (by decide)
  · exact kept 4 (by decide)
  · rfl
  · rfl
  · rfl
  have eq := kept j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  simp (disch := omega) only [put_apply, ite_eq_right, ite_true, eq]

/-- The original row restores its registers and returns to
the comparison at +1168 with the completed receiver. -/
theorem OutputWork.finish (h : OutputWork entry p bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (initial : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (stack : entry.regs 2 = hashFrame) (ret : entry.regs 1 = coreRV64SignatureHashBase + 1168)
    (pc : s.pc = coreRV64OutputWriterBase + 76) :
    CheckedArrives permissions s (OutputPost entry bytes) := by
  obtain ⟨out, path, site, kept, changes, stream⟩ :=
    h.finishAt false image size initial stack ret pc
  exact ⟨out, path, site, kept, changes, stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
