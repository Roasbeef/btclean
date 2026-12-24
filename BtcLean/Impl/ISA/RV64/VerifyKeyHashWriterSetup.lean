import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterVersion
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterReply

/-!
  # The first RV64 signing write after the constructor returns

  From the ordinary branch of SignatureHash, the same execution
  clears the receiver, initializes it and places the four version
  bytes in a separate stack slot.

  Checked claims:
  * The three checked paths share their actual intermediate states.
  * The receiver is still empty when Write is called.
  * The caller keeps the script pointer, index, transaction and
    platform registers.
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
variable {method : UInt8} {script : List UInt8}

/-- The first measured call follows the actual constructor path and
preserves the live registers for the input-count branch. -/
structure AtVersion (method : UInt8) (s t : State) : Prop where
  /-- The constructor, its return and the Write call share the same trace. -/
  path : ∃ a b, CheckedTrace permissions s a ∧ a.pc = coreRV64Sha256CtorBase ∧
    CheckedTrace permissions a b ∧ b.pc = coreRV64SignatureHashBase + 228 ∧
    CheckedTrace permissions b t
  /-- The active instruction is the SHA-256 writer. -/
  target : t.pc = coreRV64Sha256WriteBase
  /-- The return link names the count branch. -/
  link : t.regs 1 = coreRV64SignatureHashBase + 254
  /-- The arguments select the signing context and the local four bytes. -/
  args : t.regs 10 = context ∧ t.regs 11 = versionPtr ∧ t.regs 12 = 4
  /-- The caller retains the receiver, mask and prior live values. -/
  live : t.regs 20 = context ∧ t.regs 19 = mask method ∧
    ∀ j, j ∈ [2, 3, 4, 8, 9, 18, 21, 27] → t.regs j = s.regs j
  /-- The two local stores follow all the constructor writes. -/
  mem : t.mem = versionMem (ready (clear s.mem 13)) method

/-- The entire execution from the branch target to Write is checked. -/
theorem AtVersion.trace (h : AtVersion method s t) : CheckedTrace permissions s t := by
  obtain ⟨_, _, enter, _, body, _, leave⟩ := h.path
  exact enter.trans (body.trans leave)

/-- The two local stores leave the entire initialized receiver unchanged. -/
theorem AtVersion.initial (h : AtVersion method s t) : Core.Sha.Initial t.mem context := by
  rw [h.mem, versionMem]
  apply Core.Sha.Initial.after (base := versionPtr) (size := 4) _
    (fun _ _ gap => gap.read_store _ _) (away (by decide))
  exact (ready_initial _).after (base := hashFrame + 16) (size := 8)
    (fun _ _ gap => gap.read_store _ _) (away (by decide))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A reachable ordinary signing branch enters Write with the version
copied from the actual transaction and the selected mode in x19. -/
theorem startVersion (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64SignatureHashBase + 166)
    (top : s.regs 2 = hashFrame) (tx : s.regs 21 = transaction)
    (mode : readLE s.mem (hashFrame + 48) 8 = word method.toNat)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee) :
    ∃ t, AtVersion method s t := by
  obtain ⟨code, ex⟩ := image.signatureHash size
  obtain ⟨a, enter, ctor, link, ctx, saved, same, cleared⟩ := constructorCall code ex top
  rw [← pc] at enter
  have canary : readLE a.mem 0x6028 8 = 0xc0ffee := by
    rw [cleared, clear_frame _ _ _ (away (by decide)), guard]
  obtain ⟨b, run, back, keep, memory, _⟩ :=
    initReceiver ctor link ((same 2 (by decide)).trans top) ctx (image.trace enter) size canary
  rw [cleared] at memory
  have full : readLE b.mem (hashFrame + 48) 8 = word method.toNat := by
    rw [memory, ready_read _ (away (by decide)) (away (by decide)), mode]
  have stack := (keep 2 (by decide)).trans ((same 2 (by decide)).trans top)
  have receiver := (keep 20 (by decide)).trans saved
  have record := (keep 21 (by decide)).trans ((same 21 (by decide)).trans tx)
  obtain ⟨t, call, target, ret, dst, src, len, bit, held, out⟩ :=
    versionCall (run.mapped (enter.mapped code ex.2) ex.2) ex stack receiver record full
  rw [← back] at call
  rw [memory] at out
  refine ⟨t, ⟨a, b, enter, ctor, run, back, call⟩, target, ret, ⟨dst, src, len⟩,
    ⟨(held 20 (by decide)).trans receiver, bit, ?_⟩, out⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  refine (held j ?_).trans ((keep j ?_).trans (same j ?_))
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
