import BtcLean.Impl.ISA.X86.VerifyBackupInstall
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupFrame

/-!
  # Installing the two-slot backup at the common +408 join

  A set P2SH bit leads through three heap replies and both
  transfers. Publication reloads the original byte count of 48.
  A clear bit leaves the three zero pointers untouched.

  Checked claims:
  * Both branches retain the active pair and the original consensus flags.
  * Exactly the enabled branch owns a second two-item stack.
  * Both paths leave the allocator counter and resolved import intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open BtcLean.Impl.ISA.Scan (Framed)

variable {flags : Script.Flags} {signature key sig pk : List UInt8} {address : Word}
  {m : Memory} {empty : Bool}

/-- A checked path from the first RET to +408 takes the deep copy
exactly when the caller selected P2SH. -/
def Route (enabled : Bool) (ptr address : Word) (signature key : List UInt8)
    (t u : State) : Prop :=
  if enabled then ∃ v, Both ptr address signature key t v ∧ CheckedTrace permissions v u
  else CheckedTrace permissions t u

/-- The verifier preserves these fields from the two branches
through the second interpreter call. -/
structure Retained (flags : Script.Flags) (signature key : List UInt8)
    (ptr address : Word) (m : Memory) (u : State) : Prop where
  /-- The original caller and saved arguments survive. -/
  args : Unlocked live coreAMD64VerifyScriptBase sp low 0x6000 0xc0ffee (flagRegisters flags) m u
  /-- The active vector still owns exactly both unlocking payloads. -/
  main : MainStack permissions live u.mem sp (Core.SequencePool.headers 2) 2
    [(ptr, signature), (address, key)]
  /-- Protected caller reads and linked images agree with the entry memory. -/
  frame : LockFrame permissions live low sp (registers 9) m u.mem
  /-- The service counter and bulk-copy import are unchanged. -/
  supply : Supply u.mem 2
  /-- The saved selector records exactly the original bit. -/
  bit : (readLE u.mem (sp + 1896#64) 4).truncate 32 = if flags.p2sh then 1 else 0
  /-- The backup header contains either the published bounds or three zeros. -/
  backup : Output.Header u.mem (sp + 2016) (if flags.p2sh then vector else 0)
    (if flags.p2sh then vector + 48 else 0) (if flags.p2sh then vector + 48 else 0)
  /-- The enabled path owns both saved elements with their original contents. -/
  stored : flags.p2sh = true → Stored u.mem signature key

/-- The common state before preparing the locking script. -/
structure Joined (flags : Script.Flags) (signature key : List UInt8)
    (ptr address : Word) (m : Memory) (t u : State) : Prop
    extends Retained flags signature key ptr address m u where
  /-- The path starts at the same successful first return. -/
  path : Route flags.p2sh ptr address signature key t u
  /-- This is the first instruction shared by the two paths. -/
  pc : u.pc = coreAMD64VerifyScriptBase + 408
  /-- The verifier has its original frame and status pointer. -/
  regs : Live sp (registers 9) u.regs

/-- Publication writes all three backup words from the allocated
pointer and original 48-byte spill, then rejoins at +408. -/
theorem Both.install
    (h : FlagStack flags signature key ptr address (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (first : signature.length ≤ 520) (last : key.length ≤ 520)
    (enabled : flags.p2sh = true) (run : Both ptr address signature key t v) :
    ∃ u, Joined flags signature key ptr address (flagMemory m empty sig pk) t u := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨_, ⟨image, ex, _⟩, span⟩ := Split.caller (sig := sig) small
  have text : Mapped coreAMD64VerifyScriptBase verdictCode t.mem := h.frame.2 image ex span
  have stored := run.stored first last h.main.storage.2.1.head.1 h.main.storage.2.1.tail.head.1
  obtain ⟨s, b, mid, request, grant, left, right⟩ := run
  have spills : Heap.Preserved (occupied vector) sp 1920 t.mem b.mem := by
    rw [grant.memory]
    exact Heap.of_framed request.writes
  have prior := right.prior (left.prior spills)
  have kept := left.done.2.prior.trans right.done.2.prior
  have code := prior.mapped (initial span)
    (Eval.Payload.textAway (writable (by decide) (by decide)) ex) text
  have count := request.bounds.2.1
  have bit := request.bounds.2.2
  have supply := h.supply.path request.path
  rw [← grant.memory] at count bit supply
  have size := (kept _ _ (initial (held (by decide)))
    (separate (by decide) (by decide) (by decide))).trans count
  have done := right.done.1
  have pc : v.pc = coreAMD64VerifyScriptBase + 1637 := done.pc
  have phase := backupInstall (base := coreAMD64VerifyScriptBase)
    (f := v.flags) (fs := v.fsBase) code (readable (by decide))
    (writable (by decide) (by decide)) done.caller.2 done.slots.2.2 size ex
  rw [← pc] at phase
  obtain ⟨_, u, trace, loc, tls, regs, head, writes⟩ := phase
  have path : CheckedTrace permissions v u := trace
  obtain ⟨args, main, frame⟩ := restored h prior writes (tls.trans done.caller.1) regs
  have route : Route flags.p2sh ptr address signature key t u := by
    rw [Route, ite_eq_left enabled]
    exact ⟨v, ⟨s, b, mid, request, grant, left, right⟩, path⟩
  refine ⟨u, ⟨args, main, frame, (right.supply (left.supply supply)).path path,
    ?_, ?_, fun _ => stored.after (held (by decide)) writes⟩, route, loc, regs⟩
  · rw [ite_eq_left enabled, writes _ _ (separate (by decide) (by decide) (by decide)),
      kept _ _ (initial (held (by decide))) (separate (by decide) (by decide) (by decide))]
    exact bit
  rw [ite_eq_left enabled, ite_eq_left enabled]
  exact head

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
