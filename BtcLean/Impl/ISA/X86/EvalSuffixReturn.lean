import BtcLean.Impl.ISA.X86.EvalSuffixStable

/-!
  # The failed unlocking interpreter returns an occupied stack

  After reporting the failure and releasing the temporary, the
  interpreter restores the caller without releasing any of its
  main-stack storage. The verifier owns those allocations.

  Checked claims:
  * The interpreter returns through its guard with zero in RAX.
  * The caller sees the full stack and the original bad-opcode status.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open Truncated (writeError)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap : Memory}
  {base sp low fs err canary ret data stop cursor : Word} {h : Mark}
  {k : Nat} {response : State → Option State} {test : State}

/-- The interpreter's false return restores its caller and transfers
all occupied stack entries back with error status 15. -/
structure Rejected (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (sp low fs err ret array : Word) (count : Nat) (items : Items)
    (m : Memory) (t : State) : Prop where
  /-- The checked RET reaches the saved caller address. -/
  pc : t.pc = ret
  /-- The thread base is unchanged. -/
  tls : t.fsBase = fs
  /-- The stack pointer and saved registers are restored. -/
  restored : GetOp.Restored r t.regs
  /-- The reader failure makes the interpreter return false. -/
  no : t.regs 0 = 0
  /-- At least one complete payload is present. -/
  depth : 0 < items.length
  /-- All occupied slots fit the allocation. -/
  fits : items.length ≤ count
  /-- The caller's vector still names the array and its two ends. -/
  head : Output.Header t.mem (r 7) array (array + word (24 * items.length))
    (array + word (24 * count))
  /-- All occupied entries and their storage remain intact. -/
  stored : Appended p live t.mem array count items
  /-- The error store has already taken effect outside the retired scratch. -/
  reported : (err ≠ 0 → DisjointRead (low + 16) 120 err 4) → writeError t.mem err = t.mem
  /-- Masking the error slot gives the ordinary interpreter frame relation. -/
  effects : Numeric.Effects live r low sp err m (reportSuccess t.mem err)
  /-- The live executable images still have their original bytes. -/
  mapped : ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code m →
    UserSpan p.executable a code.size → Span live a code.size → Mapped a code t.mem

/-- The reached error path deletes the reader at its full capacity,
then takes the checked false return with the occupied stack intact. -/
theorem finishFailedRead (env : Inputs p live m r base sp low fs err canary data k)
    (image : Mapped base coreAMD64EvalScript m)
    (exit : ExitFrame p heap base sp fs ret err r)
    (point : Point p live r m low sp fs err ret stop h.array h.count h.items h.buf h.cap
      (base + 533) cursor h.items.length [] test)
    (no : test.regs 0 = 0)
    (cleanup : Releases p (protect live low h.array h.count h.items) response
      base sp h.buf h.cap test) :
    ∃ back, ViaDelete p (protect live low h.array h.count h.items) response
      base sp h.buf h.cap test back ∧
      Returns p back (Rejected p live r sp low fs err ret h.array h.count h.items m) := by
  have mapped := point.frame.mapped image exit.exec env.reserved.image
  have del := point.frame.mapped env.release.2.1 env.release.2.2 env.release.1
  obtain ⟨⟨pc, rs, g, mem, seg⟩, via, loc, thread, bp, result, stable⟩ :=
    releaseFailed env exit mapped del point.site point.tls point.regs no point.frame.slot
      point.frame.alt point.frame.endAlt point.reader.1 point.storage.reader.1.1 cleanup
  dsimp only at loc thread bp result stable
  subst pc seg
  have span := callerSpan h.array h.count h.items env.reserved.image
    (Output.narrow (textAway env.copy.write exit.exec) (by decide))
  have after := via.mapped mapped exit.exec span
  have code := region_mapped after 0 2048
  have ex := region_span exit.exec (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at code ex
  have saved := Reported.saved stable env exit point.frame.saved
  obtain ⟨before, out, trace, dec, step, atRet, tls, restore, answer, eq⟩ :=
    retireAfter (f := g) false code exit.access exit.stack saved bp result ex
  have kept : Reported live low sp h.array h.count h.items err test.mem out.mem :=
    eq.symm ▸ stable
  refine ⟨_, via, before, out, trace, dec, step,
    ⟨atRet, tls, restore, answer, point.storage.depth, point.storage.fits, point.head.after ?_,
      kept.stack env point.storage, kept.again env, kept.effects point.frame env.copy.depth, ?_⟩⟩
  · intro i hi
    exact kept.read env.copy.depth (env.copy.output.1.field i 8 hi)
      (env.copy.output.2.2.2.field i 8 hi) fun nz => (env.reserved.status nz).2.field i 8 hi
  intro a code initial ex span
  have hold := callerSpan h.array h.count h.items span
    (Output.narrow (textAway env.copy.write ex) (by decide))
  exact Eval.preserve (trace.tail step) (via.mapped (point.frame.mapped initial ex span) ex hold) ex

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
