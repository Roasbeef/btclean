import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterResetReturn

/-!
  # The complete linked reset between SHA-256 passes

  Reset executes from the symbol bytes in the original image.
  The receiver has the initial hash and an empty count on the
  return. The first 32-byte digest lies outside all Reset stores.

  Checked claims:
  * The caller reaches Reset with the receiver and exact return link.
  * The checked return restores the stack and supplies an empty SHA state.
  * The first digest and caller saves survive.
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
variable {bytes script : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256


/-- SignatureHash reloads the same context before calling the
linked Reset and sets the return to the second Write setup. -/
theorem resetCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (ctx : r 20 = context) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 766, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256ResetBase ∧ t.regs 1 = coreRV64SignatureHashBase + 772 ∧
      t.regs 10 = context ∧ ParserKept r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, ctx, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked Reset invocation visits the guard, all eight
stores and the return, leaving an empty receiver in x10. -/
theorem resetReceiver (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64SignatureHashBase + 766)
    (top : s.regs 2 = hashFrame) (ctx : s.regs 20 = context)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions s fun t =>
      t.pc = coreRV64SignatureHashBase + 772 ∧ t.regs 10 = context ∧
      ParserKept s.regs t.regs ∧ Changes s.mem t.mem ∧ Core.Sha.Buffered t.mem context [] := by
  obtain ⟨mapped, exec⟩ := image.signatureHash size
  obtain ⟨call, path, here, link, arg, prior, mem⟩ := resetCall mapped exec ctx
  rw [← pc] at path
  have text : Text.Mapped coreRV64Sha256ResetBase coreRV64Sha256Reset call.mem :=
    (image.trace path).mapped size (imageIndex coreRV64Sha256ResetBase) rfl (by decide +kernel)
  have ex := executable .sha256Reset (by decide +kernel)
  have cell : readLE call.mem 0xd04a98 8 = 0x6028 :=
    (image.trace path).field size rfl (by decide)
  obtain ⟨a, start, first, stack, ptr, ra, dst, same, memory⟩ :=
    resetStart text ex ((prior 2 (by decide)).trans top) cell (by rw [mem]; exact guard)
  rw [← here] at start
  obtain ⟨b, body, second, keep, written⟩ :=
    resetWords (start.mapped text ex.2) ex (dst.trans arg)
  rw [← first] at body
  rw [memory, mem, dst, arg] at written
  change b.mem = started s.mem at written
  have canary : readLE b.mem (base + 8) 8 = readLE b.mem 0x6028 8 := by
    rw [written]
    exact started_guard guard
  have ret := (keep 1 (by decide)).trans (ra.trans link)
  have receiver := (keep 10 (by decide)).trans (dst.trans arg)
  obtain ⟨t, done, resume, spEq, held, finish⟩ :=
    resetReturn (body.mapped (start.mapped text ex.2) ex.2) ex
      ((keep 2 (by decide)).trans stack) receiver ((keep 13 (by decide)).trans ptr) ret canary
  rw [← second] at done
  rw [written] at finish
  refine ⟨t, path.trans (start.trans (body.trans done)), resume,
    (held 10 (by decide)).trans receiver, ?_, by rw [finish]; exact resetChanges _,
    by rw [finish]; exact (resetInitial _).buffered⟩
  intro j hj
  by_cases atStack : j = 2
  · subst j
    exact spEq.trans top.symm
  have old := prior j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  refine (held j ?_).trans ((keep j (by omega)).trans ((same j ?_).trans old))
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
