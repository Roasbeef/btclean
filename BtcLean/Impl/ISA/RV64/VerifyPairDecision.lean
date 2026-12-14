import BtcLean.Impl.ISA.RV64.VerifyPairFinish
import BtcLean.Impl.ISA.RV64.VerifyShort
import BtcLean.Impl.ISA.RV64.VerifyFalse

/-!
  # Preserving the two stack entries through the RV64 verdict

  A false top item exits before any template checks. A true item
  reaches both the template code and the final witness test. The
  temporary stores and status update must preserve both headers.

  Checked claims:
  * Routing and reporting preserve the header fields used by cleanup.
  * A published status and verdict survive all three release calls and
    the checked return to the caller.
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

variable {low code : Word}

private theorem TwoItems.after (items : TwoItems p live m sp array ptr addr n k)
    (frame : Keeps sp 56 104 m heap)
    (same : ∀ i : Nat, i + 8 ≤ 48 →
      readLE heap (array + word i) 8 = readLE m (array + word i) 8) :
    TwoItems p live heap sp array ptr addr n k := by
  obtain ⟨⟨start, endAt, last⟩, first, second, data, slots, top⟩ := items
  rw [BitVec.add_assoc] at endAt last
  refine ⟨⟨(frame 56 (by decide) (by decide)).trans start, ?_, ?_⟩,
    first.after (fun i hi => same _ (by omega)), second.after ?_, data, slots, top⟩
  · rw [BitVec.add_assoc]
    exact (frame 64 (by decide) (by decide)).trans endAt
  · rw [BitVec.add_assoc]
    exact (frame 72 (by decide) (by decide)).trans last
  intro i hi
  have rest := same (24 + i) (by omega)
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at rest
  exact rest

/-- The temporary writes in the template paths miss both stack
entries and preserve their shared outer header. -/
theorem TwoItems.routed (items : TwoItems p live m sp array ptr addr n k)
    (change : Routed sp low m heap)
    (safe : DisjointRead sp 128 array 48) (away : DisjointRead low 120 array 48) :
    TwoItems p live heap sp array ptr addr n k :=
  items.after change.1 fun i hi =>
    change.2.2.1 _ _ (safe.field i 8 hi) (away.field i 8 hi)

/-- The optional Script status lives outside both stack entries.
The checked destructor can still read their pointers and capacities. -/
theorem TwoItems.reported (items : TwoItems p live m sp array ptr addr n k)
    (slot : StatusSlot p live sp guard array (r 15)) :
    TwoItems p live (report m (r 15) code) sp array ptr addr n k := by
  have frame := keeps_report (lo := 56) m code (fun nz => (slot nz).2.2.1)
  apply items.after (fun off lo hi => frame off lo (by omega))
  intro i hi
  by_cases absent : r 15 = 0
  · rw [report, ite_eq_left absent]
  have gap := (items.slots.apart ((slot absent).2.1.mono fun _ h => .inl h)).flip
  rw [report, ite_eq_right absent, (gap.field i 8 hi).read_store]

/-- After the verdict is selected, a checked path reaches the
destructor and the three releases precede the verifier's return. -/
def ThroughPair (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array ptr addr : Word) (n k : Nat) (s : State) (post : State → Prop) : Prop :=
  ∃ start back, CheckedTrace p s start ∧ start.pc = base + 380 ∧
    PairDeleted p live response base sp array ptr addr n k start back ∧ Returns p back post

/-- A status already written at the destructor entry and the
corresponding verdict survive both payload releases, the array
release and the guard check. -/
theorem returnReportedPair (env : Cleanup p live base sp guard canary r m)
    (items : TwoItems p live m sp array ptr addr n k)
    (slot : StatusSlot p live sp guard array (r 15))
    (path : CheckedTrace p s t) (dest : t.pc = base + 380)
    (ready : Ready r sp guard verdict t.regs) (written : t.mem = report m (r 15) code)
    (runtime : PairReleases p live response base sp array ptr addr n k t) :
    ThroughPair p live response base sp array ptr addr n k s (fun out =>
      out.pc = r 1 ∧ GetOp.Restored r out.regs ∧ out.regs 10 = verdict ∧
      (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = code.truncate 32) ∧
      Tokenizer.Keeps live (report m (r 15) code) out.mem) := by
  have after : Cleanup p live base sp guard canary r t.mem := by
    rw [written]
    exact env.reported slot
  have pair : TwoItems p live t.mem sp array ptr addr n k := by
    rw [written]
    exact items.reported slot
  obtain ⟨back, release, before, out, trace, ret, step, link, restored, result, kept⟩ :=
    finishTwo after dest ready.1 ready.2.1 ready.2.2 pair runtime
  rw [written] at kept
  refine ⟨t, back, path, dest, release, before, out, trace, ret, step,
    link, restored, result, ?_, kept⟩
  intro present
  rw [kept.read (slot present).2.1, report, ite_eq_right present, readLE_store32]

end BtcLean.Impl.ISA.RV64.Verify
