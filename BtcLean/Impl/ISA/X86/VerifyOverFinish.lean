import BtcLean.Impl.ISA.X86.VerifyOverFields

/-!
  # Releasing the x86-64 singleton after an interpreter error

  The failed locking interpreter returns ownership of its singleton.
  The verifier preserves the operation count error while releasing
  the payload, when present, and the stack allocation.

  Checked claims:
  * The verifier restores the caller and returns false, retaining
    status six when requested and preserving protected reads.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open VectorFrame (zeroAdd)
open Eval (CountFailure countError)
open Eval.Numeric (Effects)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary ret err data stop fresh buf cap : Word} {s t u : State}
  {live remaining : Word → Prop} {holds : Memory → Prop} {response : State → Option State}
  {op : UInt8} {n : Nat}

/-- The verifier has the linked failure branch outside the existing
entry prefix, with execution permission through the allocations. -/
def FailureImage (p : Permissions) (live : Word → Prop) (m : Memory) (base : Word) : Prop :=
  Mapped (base + 1216) failureCode m ∧ UserSpan p.executable (base + 1216) failureCode.size ∧
    Span live (base + 1216) failureCode.size

/-- The error path releases the failed interpreter's singleton and
returns false with the existing operation count status. -/
theorem finishCount
    (image : FailureImage p live u.mem base) (path : CheckedTrace p u s)
    (start : LockingCall base sp fs canary r u.mem s)
    (done : CountFailure holds live s.regs s.mem low sp fs (r 9) (base + 523) fresh t)
    (old : Cleanup p remaining base sp fs canary ret r s.mem)
    (subset : ∀ a, remaining a → live a) (frame : Span live sp 2640)
    (key : DisjointRead low 136 (fs + 40) 8) (depth : sp = low + 136)
    (status : Status p sp (r 9)) (protectedSlot : r 9 ≠ 0 → Span remaining (r 9) 4)
    (item : OneItem p t.mem sp fresh buf cap) (away : Outside sp (r 9) fresh 24)
    (images : ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code s.mem →
      UserSpan p.executable a code.size → Span live a code.size → Mapped a code t.mem)
    (runtime : ∀ u, CheckedTrace p t u → u.pc = base + 750 →
      Releases p remaining response base sp fresh buf cap u) :
    ThroughCleanup p remaining response base sp fresh buf cap t
      (Returned r remaining u.mem sp low fs ret false 6) := by
  obtain ⟨same, keep⟩ := countFields start.1 done status depth frame
  have env := old.afterCount subset frame key depth same keep images
  have backup : Backup s.mem sp := start.2.2.2.2.1.2.2.2.2
  obtain ⟨tail, ex, reserve⟩ := image
  have code := images (Eval.preserve path tail ex) ex reserve
  obtain ⟨_, u, run, addr, thread, leave, route⟩ :=
    routeCount start.1 done env.code.1 env.code.2.1 code ex env.access env.write
      (same.backup backup)
  obtain ⟨enter, mid, back, clean, dest, payload, free, before, out, trace, stop, step, pc,
      tls, restored, value, result, final⟩ :=
    returnDecision env status protectedSlot item away run addr thread leave route
      (runtime u run addr)
  refine ⟨enter, mid, back, clean, dest, payload, free, before, out, trace, stop, step,
    pc, tls, restored, value, result, ?_⟩
  intro a k safe
  have prior := keep a k ⟨safe.1.mono subset, safe.2⟩
  exact (final a k safe.1 safe.2.2).trans (prior.trans (start.2.1 a k safe.2.2))

end BtcLean.Impl.ISA.X86.Verify
