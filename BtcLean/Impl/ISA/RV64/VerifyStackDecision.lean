import BtcLean.Impl.ISA.RV64.VerifyStackView
import BtcLean.Impl.ISA.RV64.VerifyPairDecision

/-!
  # Returning from the RV64 verifier with a nonempty stack

  The stack may contain spare capacity. All occupied slots
  remain readable after the optional status write and their
  destructors run before the caller observes the result.

  Checked claims:
  * Every payload and then the array are released through the
    pinned instructions after the status write.
  * The register verdict and requested status reach the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {remaining : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

/-- After the verdict is selected, a checked path reaches the
destructor and the payload and array releases precede the verifier's return. -/
def ThroughStack (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array : Word) (capacity : Nat) (items : Items)
    (s : State) (post : State → Prop) : Prop :=
  ∃ start back, CheckedTrace p s start ∧ start.pc = base + 380 ∧
    StackDeleted p live response base sp array capacity items start back ∧ Returns p back post

/-- A status already written at the destructor entry and the
corresponding verdict survive all payload releases, the array
release and the guard check. -/
theorem returnReportedStack (env : Cleanup p live base sp guard canary r m)
    (view : MainStack p live m sp array capacity items)
    (slot : StatusSlot p live sp guard array (r 15))
    (path : CheckedTrace p s t) (dest : t.pc = base + 380)
    (ready : Ready r sp guard verdict t.regs) (written : t.mem = report m (r 15) code)
    (runtime : StackReleases p live response base sp array capacity items t) :
    ThroughStack p live response base sp array capacity items s (fun out =>
      out.pc = r 1 ∧ GetOp.Restored r out.regs ∧ out.regs 10 = verdict ∧
      (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = code.truncate 32) ∧
      Tokenizer.Keeps live (report m (r 15) code) out.mem) := by
  have after : Cleanup p live base sp guard canary r t.mem := by
    rw [written]
    exact env.reported slot
  have stack : MainStack p live t.mem sp array capacity items := by
    rw [written]
    exact view.reported slot
  obtain ⟨back, release, before, out, trace, ret, step, link, restored, result, kept⟩ :=
    finishStack after dest ready.1 ready.2.1 ready.2.2 stack.header stack.nonempty stack.fits
      stack.slots stack.owned stack.entries runtime
  rw [written] at kept
  refine ⟨t, back, path, dest, release, before, out, trace, ret, step,
    link, restored, result, ?_, kept⟩
  intro present
  rw [kept.read (slot present).2.1, report, ite_eq_right present, readLE_store32]

end BtcLean.Impl.ISA.RV64.Verify
