import BtcLean.Impl.ISA.X86.VerifyPairReturn
import BtcLean.Impl.ISA.X86.VerifyOutcome

/-!
  # The x86-64 verifier verdict after the three releases

  The route to the main destructor can write the status and spill
  into the verifier frame. The array and its capacity must survive
  those writes. The caller observes the status and saved result.

  Checked claims:
  * The two payload releases and the array release preserve the status.
  * The verifier returns the selected Boolean with its caller restored.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp fs canary ret array ptr address buf cap err code : Word} {ok : Bool}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {n k : Nat}

/-- The full two-item stack has two exact payload capacities. -/
def PairHeaders (m : Memory) (sp array ptr address : Word) (n k : Nat) : Prop :=
  readLE m (sp + 2000#64) 8 = array + 48 ∧
  Core.Output.Header m array ptr (ptr + word n) (ptr + word n) ∧
  Core.Output.Header m (array + 24) address (address + word k) (address + word k)

/-- The three output vectors determine all the fields used by the destructor. -/
theorem pairHeaders
    (stack : Core.Output.Header m (sp + 1984#64) array (array + 48) (array + 48))
    (first : Core.Output.Header m array ptr (ptr + word n) (ptr + word n))
    (second : Core.Output.Header m (array + 24) address (address + word k)
      (address + word k)) : PairHeaders m sp array ptr address n k := by
  have cap := stack.2.2
  rw [BitVec.add_assoc] at cap
  exact ⟨cap, first, second⟩

/-- Both header reads survive the status store and verifier spills.
The array capacity is above the last spill. -/
theorem Routed.pair (route : Routed m heap sp err code) (slot : Status p sp err)
    (items : PairHeaders m sp array ptr address n k) (away : Outside sp err array 48) :
    PairHeaders heap sp array ptr address n k := by
  have field (off i : Nat) (fits : off + 24 ≤ 48) (limit : i + 8 ≤ 24) :=
    route.preserved _ _ ⟨(away.1.field off 24 fits).field i 8 limit,
      fun nz => ((away.2 nz).field off 24 fits).field i 8 limit⟩
  obtain ⟨capacity, first, second⟩ := items
  refine ⟨?_, first.after (fun i hi => by simpa using field 0 i (by decide) hi),
    second.after (fun i hi => field 24 i (by decide) hi)⟩
  obtain ⟨_, _, same, spill⟩ := route
  have gap : DisjointRead sp 1968 (sp + 2000#64) 8 := by
    conv => arg 1; rw [← BitVec.add_zero sp]
    exact DisjointRead.atOffsets _ (dst := 0) (by decide)
  rw [spill _ _ gap, report_read slot _ _ _ _ (by decide), same, capacity]

/-- The checked path from the caller's decision reaches the destructor
before the three deallocations and the real verifier return. -/
def ThroughPair (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array ptr address : Word) (n k : Nat) (s : State) (post : State → Prop) : Prop :=
  ∃ start, CheckedTrace p s start ∧ start.pc = base + 750 ∧
    ViaPairDelete p live response base sp array ptr address n k start post

/-- The linked releases preserve the reported status, the result
register and all protected reads outside the verifier's writable
regions. The caller sees the saved Boolean through the actual RET. -/
theorem returnPairDecision (env : Cleanup p live base sp fs canary ret r s.mem)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (owned : PairOwned p live array ptr address n k)
    (items : PairHeaders s.mem sp array ptr address n k) (away : Outside sp (r 9) array 48)
    (path : CheckedTrace p s t) (entry : t.pc = base + 750) (thread : t.fsBase = fs)
    (leave : Leaving sp array (array + 48) ok t.regs)
    (route : Routed s.mem t.mem sp (r 9) code)
    (runtime : PairReleases p live response base sp array ptr address n k t) :
    ThroughPair p live response base sp array ptr address n k s
      (Decided r live s.mem sp fs ret code ok) := by
  subst fs
  obtain ⟨capacity, first, second⟩ := route.pair slot items away
  obtain ⟨mid, back, payloads, release, before, out, trace, stop, step, link, tls, restored,
      result, same⟩ :=
    finishPair (env.routed path route slot) entry leave owned (away.1.storeField 1864 104
      (by decide)) capacity first second runtime
  refine ⟨t, path, entry, mid, back, payloads, release, before, out, trace, stop, step,
    link, tls, restored, result, ?_, ?_⟩
  · intro h
    rw [same _ _ (keep h) ((slot h).2.flip.storeField 1864 104 (by decide))]
    exact route.status slot h
  · intro a j span outside
    exact (same a j span (outside.1.storeField 1864 104 (by decide))).trans
      (route.preserved a j outside)

/-- From the success or unexpected-witness decision with an empty
saved stack, the verifier writes status 0 or 42 when requested, skips
both empty vectors and runs the full main stack destructor. -/
theorem returnPairPublished (env : Cleanup p live base sp fs canary ret r s.mem)
    (mapped : Mapped base verdictCode s.mem) (exec : UserSpan p.executable base verdictCode.size)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (owned : PairOwned p live array ptr address n k)
    (items : PairHeaders s.mem sp array ptr address n k) (away : Outside sp (r 9) array 48)
    (copy : EmptyCopy s.mem sp)
    (decision : Decision base sp fs (r 9) array (array + 48) s.mem ok s)
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 750 →
      PairReleases p live response base sp array ptr address n k start) :
    ThroughPair p live response base sp array ptr address n k s
      (Decided r live s.mem sp fs ret (finalCode ok) ok) := by
  obtain ⟨_, start, path, entry, thread, leave, writes⟩ :=
    publish mapped env.access env.write slot copy decision exec
  refine returnPairDecision env slot keep owned items away path entry thread leave ?_
    (runtime _ path entry)
  rw [writes]
  exact ⟨s.mem, fun _ _ _ => rfl, rfl,
    fun a j gap => released_frame _ _ a j (gap.storeField 1912 48 (by decide))⟩

end BtcLean.Impl.ISA.X86.Verify
