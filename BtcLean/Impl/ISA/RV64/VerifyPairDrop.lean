import BtcLean.Impl.ISA.RV64.VerifyRelease
import BtcLean.Impl.ISA.RV64.EvalPayloadBuffer

/-!
  # Releasing an entry in the RV64 verifier's main stack

  A nonempty buffer has a non-null address. Each iteration of the
  destructor calls the linked sized delete with that address and the
  capacity from the current header. The end iterator may lie beyond
  the next entry.

  Checked claims:
  * The checked call reaches the mapped symbol at the expected link.
  * A response preserves the verifier's verdict and both cursors.
  * After the last entry the array release returns through the guard
    check with the caller's saved registers and verdict.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive freshPrior)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary verdict buf cap fresh link ptr size array addr last limit : Word}
  {live keep : Word → Prop} {response : State → Option State} {s t u v : State}
  {n k : Nat}

/-- Only a checked request at the linked symbol needs an ABI response. -/
def DeleteResponse (p : Permissions) (keep : Word → Prop) (response : State → Option State)
    (base sp link ptr size : Word) (s : State) : Prop :=
  ∀ call, Request p base sp link ptr size s call →
    ∃ back, response call = some back ∧ GetOp.Resumes keep call back

/-- A non-null payload is selected at its own header, with the end
iterator and the verdict still in the saved registers. -/
def SelectedPayload (base sp guard verdict fresh limit buf : Word)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 436 ∧ t.mem = m ∧ Leaving r sp guard verdict t.regs ∧
  t.regs 8 = fresh ∧ t.regs 9 = limit ∧ t.regs 10 = buf

/-- The selected payload is released at its stored capacity. The
verifier resumes at the cursor increment with the same verdict. -/
theorem releaseSelected (env : Cleanup p live base sp guard canary r s.mem)
    (path : CheckedArrives p s (SelectedPayload base sp guard verdict fresh limit buf r s.mem))
    (read : DataAccess p.readable (fresh + 16) 8)
    (endAt : readLE s.mem (fresh + 16) 8 = buf + cap) (nz : buf ≠ 0)
    (runtime : DeleteResponse p keep response base sp 448 buf cap s) :
    ∃ t, ViaDelete p keep response base sp 448 buf cap s t ∧ t.pc = base + 448 ∧
      Leaving r sp guard verdict t.regs ∧ t.regs 8 = fresh ∧ t.regs 9 = limit ∧
      Tokenizer.Keeps keep s.mem t.mem := by
  obtain ⟨⟨pc, rs, mem⟩, trace, here, same, leave, cursor, stop, value⟩ := path
  dsimp only at here same leave cursor stop value
  subst pc mem
  obtain ⟨call, next, args, intact, idx, last⟩ :=
    dropPayloadAt env.code.1 leave cursor stop value read endAt env.code.2.1
  have ask := env.request (trace.trans next) args intact.1 nz
  obtain ⟨back, reply, kept⟩ := runtime call ask
  exact ⟨back, ⟨call, ask, reply, kept⟩, kept.1.trans args.2.1, Leaving.resumed intact kept,
    (kept.2.1 8 (by decide)).trans idx, (kept.2.1 9 (by decide)).trans last,
    fun a h => (kept.2.2 a h).trans (congrFun args.2.2.2.2 a)⟩

/-- At the last cursor increment the verifier frees the whole array
at its stored capacity and returns its prior verdict. -/
theorem returnArray (env : Cleanup p live base sp guard canary r s.mem)
    (atEnd : s.pc = base + 448) (leave : Leaving r sp guard verdict s.regs)
    (start : readLE s.mem (sp + 56) 8 = fresh)
    (endAt : readLE s.mem (sp + 72) 8 = fresh + size)
    (item : s.regs 8 = last) (stop : s.regs 9 = last + 24) (nz : fresh ≠ 0)
    (runtime : DeleteResponse p live response base sp 472 fresh size s) :
    ∃ back, ViaDelete p live response base sp 472 fresh size s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  obtain ⟨pc, regs, m⟩ := s
  dsimp only at atEnd leave start endAt item stop env
  subst pc
  have align : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨call, path, args, intact⟩ :=
    dropArray env.code.1 env.frame.1 align leave start endAt item stop nz env.code.2.1
  have ask := env.request path args intact.1 nz
  obtain ⟨⟨addr, out, final⟩, reply, kept⟩ := runtime call ask
  have loc := kept.1.trans args.2.1
  dsimp only at loc
  subst addr
  refine ⟨_, ⟨call, ask, reply, kept⟩, ?_⟩
  have stable : Tokenizer.Keeps live m final := fun a h =>
    (kept.2.2 a h).trans (congrFun args.2.2.2.2 a)
  have after := env.after stable
  obtain ⟨here, gp, tp, key, result⟩ := Leaving.resumed intact kept
  obtain ⟨before, after, trace, ret, step, link, restored, val, eq⟩ :=
    retire after.code.1 after.frame.1 align after.caller.1 after.caller.2 here gp tp key after.saved
      after.key.1 after.key.2.2 after.code.2.1
  exact ⟨before, after, trace, ret, step, link, restored, val.trans result, eq.symm ▸ stable⟩

end BtcLean.Impl.ISA.RV64.Verify
