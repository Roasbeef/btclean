import BtcLean.Impl.ISA.X86.VerifyZeroKeyFrame

/-!
  # Publishing the saved empty-key stack on x86-64

  The two branches rejoin at the same verifier instruction. On the
  enabled path publication uses the reached vector and its saved size.

  Checked claims:
  * The copied signature and the occupied empty slot survive the
    linked publication.
  * The saved flag word and the original stack are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

/-- A checked path from the first RET to +408 takes the deep copy
exactly when the caller selected P2SH. -/
def ZeroKeyRoute (enabled : Bool) (signature : List UInt8)
    (t u : State) : Prop :=
  if enabled then ∃ v, ZeroKeyBoth signature t v ∧ CheckedTrace permissions v u
  else CheckedTrace permissions t u

/-- The common state before preparing the locking script. -/
structure ZeroKeyJoined (flags : Script.Flags) (signature : List UInt8)
    (m : Memory) (t u : State) : Prop
    extends ZeroKeyRetained flags signature m u where
  /-- The path starts at the same successful first return. -/
  path : ZeroKeyRoute flags.p2sh signature t u
  /-- This is the first instruction shared by the two paths. -/
  pc : u.pc = coreAMD64VerifyScriptBase + 408
  /-- The verifier has its original frame and status pointer. -/
  regs : Live sp (registers 9) u.regs

/-- Publication writes all three backup words from the allocated
pointer and original 48-byte spill, then rejoins at +408. -/
theorem ZeroKeyBoth.install
    (h : ZeroKeyStack flags signature (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (size : signature.length ≤ 520)
    (enabled : flags.p2sh = true) (run : ZeroKeyBoth signature t v) :
    ∃ u, ZeroKeyJoined flags signature (flagMemory m empty sig pk) t u := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨_, ⟨image, ex, _⟩, span⟩ := Split.caller (sig := sig) small
  have text : Mapped coreAMD64VerifyScriptBase verdictCode t.mem := h.frame.2 image ex span
  have stored := run.stored size
  obtain ⟨s, b, mid, request, grant, left, right⟩ := run
  have spills : Heap.Preserved (occupied vector) sp 1920 t.mem b.mem := by
    rw [grant.memory]
    exact Heap.of_framed request.writes
  have prior := (spills.trans fun _ _ span gap =>
    left.slot.kept.prior _ _ span (gap.storeField 1864 8 (by decide))).trans fun _ _ span gap =>
      right.kept.prior _ _ span (gap.storeField 1864 8 (by decide))
  have kept := left.slot.kept.prior.trans right.kept.prior
  have code := prior.mapped (initial span)
    (Eval.Payload.textAway (writable (by decide) (by decide)) ex) text
  have count := request.bounds.2.1
  have bit := request.bounds.2.2
  have supply := h.supply.path request.path
  rw [← grant.memory] at count bit supply
  have size := (kept _ _ (initial (held (by decide)))
    (separate (by decide) (by decide) (by decide))).trans count
  have pc : v.pc = coreAMD64VerifyScriptBase + 1637 := right.pc
  have phase := backupInstall (base := coreAMD64VerifyScriptBase)
    (f := v.flags) (fs := v.fsBase) code (readable (by decide))
    (writable (by decide) (by decide)) right.caller.2 right.array size ex
  rw [← pc] at phase
  obtain ⟨_, u, trace, loc, tls, regs, head, writes⟩ := phase
  have path : CheckedTrace permissions v u := trace
  obtain ⟨args, main, frame⟩ := zeroKeyRestored h prior writes (tls.trans right.caller.1) regs
  have route : ZeroKeyRoute flags.p2sh signature t u := by
    rw [ZeroKeyRoute, ite_eq_left enabled]
    exact ⟨v, ⟨s, b, mid, request, grant, left, right⟩, path⟩
  refine ⟨u, ⟨args, main, frame, ((left.supply supply).path right.path).path path,
    ?_, ?_, fun _ => stored.after (held (by decide)) writes⟩, route, loc, regs⟩
  · rw [ite_eq_left enabled, writes _ _ (separate (by decide) (by decide) (by decide)),
      kept _ _ (initial (held (by decide))) (separate (by decide) (by decide) (by decide))]
    exact bit
  rw [ite_eq_left enabled, ite_eq_left enabled]
  exact head

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
