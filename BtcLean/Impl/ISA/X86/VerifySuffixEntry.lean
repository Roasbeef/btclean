import BtcLean.Impl.ISA.X86.VerifySuffixResources
import BtcLean.Impl.ISA.X86.EvalSuffixReturn

/-!
  # Reaching a bad push after a nonempty stack prefix

  The original VerifyScript call supplies a separate unlocking buffer.
  The interpreter uses the same responder for all earlier payloads and
  for the final delete of the reader buffer.

  Checked claims:
  * The verified prefix stores exactly the successfully decoded pushes.
  * The failed read and reader cleanup reach VerifyScript+324 with the
    occupied stack intact and the interpreter's result equal to zero.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Full

open BtcLean.Impl.Btcd.RiscV (Memory)
open Core.FullUnlock (src)
open RV64.EngineWitness (separate)
open Tokenizer (word)
open VerifyWitness (sp low)
open Script (Token)
open KeyHash (flagRegisters)
open SpendImages EvalImages
open Eval.Payload.Sequence (Mark FailedRead protect reachFailedRead finishFailedRead)

set_option maxRecDepth 65536

/-- A single entry and interpreter call reach the failed read, release
the reader and execute RET with the same caller stack still present. -/
def FailedPrefix (flags : Script.Flags) (m : Memory) (sig : List UInt8)
    (s : State) (h : Mark) (t : State) : Prop :=
  ∃ test back last,
    CheckedTrace permissions ⟨coreAMD64VerifyScriptBase, flagRegisters flags,
      .unknown, m, 0x6000⟩ s ∧
    UnlockingCall coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee (flagRegisters flags) m s ∧
    FailedRead permissions live respond 0 move sp low 0x6000 src (src + word sig.length)
      sig s h test ∧
    Eval.Payload.ViaDelete permissions (protect live low h.array h.count h.items)
      respond coreAMD64EvalScriptBase sp h.buf h.cap test back ∧
    CheckedTrace permissions back last ∧
    firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧
    CheckedStep permissions last t ∧
    Eval.Payload.Sequence.Rejected permissions live s.regs sp low 0x6000 (flagRegisters flags 9)
      (coreAMD64VerifyScriptBase + 324) h.array h.count h.items s.mem t

/-- A bounded nonempty prefix of bounded pushes followed by a failed read
returns false to the verifier for any consensus flags and locking script. -/
theorem reachSuffix [supplied : Core.CallerMemory (BitVec 64)] {sig pk : List UInt8}
    (flags : Script.Flags) (pos : 1 ≤ (Token.readAll sig).length)
    (depth : (Token.readAll sig).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll sig, 0 < t.data.length ∧ t.data.length ≤ 520)
    (invalid : ¬Spend.Parses sig) (short : sig.length ≤ 10000) (small : pk.length ≤ 10000) :
    ∃ s h t, FailedPrefix flags (memory sig pk) sig s h t := by
  have srcAt : src.toNat = 0x14000 := rfl
  have allowed := flagRegisters.push flags
  have res := resources short small flags
  have ctx := context short small
  have unlock := unlocking short small
  obtain ⟨_, s, path, start⟩ := reachUnlocking (r := flagRegisters flags) (f := .unknown)
    ctx (original short small).1 rfl allowed.1
  obtain ⟨prog, env, nulls, apart, policy, initial⟩ :=
    res.unlockAdmitted ctx allowed.2.1 unlock (held (by omega))
      (separate (by decide) (by omega) (.inr (by change 0x14000 + _ ≤ 0x27538; omega)))
      (readable (by omega)) (held (by decide +kernel)) path start
  have object : Eval.Numeric.Outside live low (s.regs 7) (s.regs 6) 32 := by
    rw [start.1.2.2.2.2.2.1, start.1.2.2.2.2.2.2.1]
    rw [show flagRegisters flags 7 = registers 7 by rfl]
    exact ⟨held (by decide), separate (by decide) (by decide) (by decide),
      unlock.object.1.storeField 1984 24 (by decide)⟩
  have pool : Supply s.mem 0 := (supply short small).frame (fun _ safe => path.frame safe)
  have runtime := Suffix.runtime (data := src) (stop := src + word sig.length)
    pool start.1 rfl depth (fun t member => (bounds t member).2)
  have result := reachFailedRead prog env nulls apart object short policy pos depth
    bounds invalid runtime
  dsimp only at result
  rw [initial] at result
  obtain ⟨h, test, heap, failed, exit, point⟩ := result
  obtain ⟨_, _, _, _, _, _, no, _⟩ := id failed
  obtain ⟨back, via, last, t, trace, dec, step, done⟩ :=
    finishFailedRead (h := h) env prog.ready.text exit point no (readerRelease _ test)
  exact ⟨s, h, t, test, back, last, path, start, failed, via, trace, dec, step, done⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Full
