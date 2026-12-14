import BtcLean.Impl.ISA.RV64.VerifySavedRelease
import BtcLean.Impl.ISA.RV64.VerifySavedDecision

/-!
  # Returning after two RV64 stack destructors

  Checked claims:
  * The saved stack requests leave the source fields readable.
  * The subsequent main stack requests target the source buffers.
  * The final instruction returns the computed verdict and preserves
    the status and other live bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary verdict buf fresh dst ptr : Word}
  {live : Word → Prop} {response : State → Option State} {s t : State}

open BtcLean.Impl.ISA.Core

/-- At each reached call, sized delete resumes at the link and
preserves the memory needed for the remaining requests. -/
def BothReleases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf fresh dst ptr : Word) (s : State) : Prop :=
  SavedReleases p (sourceLive live buf fresh) response base sp dst ptr s ∧
    ∀ mid back, ViaDelete p (vectorLive live buf fresh dst) response base sp 402 ptr 1 s mid →
      ViaDelete p (sourceLive live buf fresh) response base sp 424 dst 24 mid back →
      back.pc = base + 424 → Releases p live response base sp fresh buf 1 back

/-- The path contains four sized deletes, each with its own
checked request, and retires the caller's return instruction. -/
def ThroughBoth (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf fresh dst ptr : Word) (s : State) (post : State → Prop) : Prop :=
  ∃ start first second third fourth, CheckedTrace p s start ∧ start.pc = base + 380 ∧
    ViaDelete p (vectorLive live buf fresh dst) response base sp 402 ptr 1 start first ∧
    ViaDelete p (sourceLive live buf fresh) response base sp 424 dst 24 first second ∧
    ViaDelete p (withElement live fresh) response base sp 448 buf 1 second third ∧
    ViaDelete p live response base sp 472 fresh 24 third fourth ∧ Returns p fourth post

/-- The original vector and its stack header survive the two
saved-stack calls when the runtime preserves their live ranges. -/
theorem OneItem.afterSaved {outer : Word → Prop}
    (one : OneItem p m sp fresh buf 1)
    (item : StackMove.Allocation outer p fresh)
    (frame : Span live sp 720)
    (keep : Tokenizer.Keeps (sourceLive live buf fresh) m heap) :
    OneItem p heap sp fresh buf 1 := by
  obtain ⟨stack, nz, read, align, value, limit⟩ := one
  have fields : Span (sourceLive live buf fresh) fresh 24 := elementSpan item
  have slots := stackKept (lo := 0) keep (frame.mono (fun _ h => .inl (.inl h)))
  unfold Keeps at slots
  refine ⟨?_, nz, read, align, ?_, ?_⟩
  · simpa (disch := decide) only [Single, slots] using stack
  · exact (keep.read (by simpa using fields.field 0 8 (by decide))).trans value
  · exact (keep.read (fields.field 16 8 (by decide))).trans limit

/-- The verifier deletes the saved payload and vector, then the
main payload and vector. It returns the decision and the optional
status to the original caller. -/
theorem returnBoth {ok : Bool} {outer : Word → Prop}
    (env : Cleanup p live base sp guard canary r m)
    (mapped : Text.Mapped base verdictCode m) (ex : TextAccess p base verdictCode.size)
    (decision : Decision base sp guard r m ok s)
    (copy : Output.Header m (sp + 80) dst (dst + 24) (dst + 24))
    (null : readLE m (sp + 104) 8 = 0)
    (one : OneItem p m sp fresh buf 1)
    (item : StackMove.Allocation outer p fresh)
    (read : Span p.readable dst 24) (aligned : dst.toNat % 8 = 0)
    (value : readLE m dst 8 = ptr) (limit : readLE m (dst + 16) 8 = ptr + 1)
    (nz : ptr ≠ 0) (allocated : dst ≠ 0) (byte : buf ≠ 0)
    (slot : StatusSlot p live sp guard fresh (r 15))
    (safe : r 15 ≠ 0 → DisjointRead (r 15) 4 dst 24)
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      BothReleases p live response base sp buf fresh dst ptr start) :
    ThroughBoth p live response base sp buf fresh dst ptr s (Decided r live m ok) := by
  obtain ⟨pc, same, args⟩ := decision
  subst m
  have align : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨start, path, dest, written, ready⟩ := publishSaved mapped env.frame.1 align pc args
    copy null (fun h => (slot h).1) (fun h => (slot h).2.2.1) ex
  have after : Cleanup p live base sp guard canary r start.mem := by
    rw [written]
    exact env.reported slot
  have main : OneItem p start.mem sp fresh buf 1 := by
    rw [written]
    exact one.reported slot
  have preserved {i : Nat} (hi : i + 8 ≤ 24) :
      readLE start.mem (dst + BitVec.ofNat 64 i) 8 =
        readLE s.mem (dst + BitVec.ofNat 64 i) 8 := by
    rw [written]
    by_cases absent : r 15 = 0
    · rw [report, ite_eq_left absent]
    rw [report, ite_eq_right absent, ((safe absent).field i 8 hi).read_store]
  have a : readLE start.mem dst 8 = ptr := by
    exact (by simpa using preserved (i := 0) (by decide) :
      readLE start.mem dst 8 = readLE s.mem dst 8).trans value
  have b := (preserved (i := 16) (by decide)).trans limit
  have calls := runtime start path dest
  obtain ⟨first, second, payload, header, loc, leaving, same⟩ :=
    releaseSaved after (fun _ h => .inl (.inl h)) dest ready read aligned a b nz allocated calls.1
  have unchanged : Tokenizer.Keeps live start.mem second.mem :=
    fun x h => same x (.inl (.inl h))
  obtain ⟨stack, ptrNz, span, words, data, endPtr⟩ := main.afterSaved item env.frame.2 same
  obtain ⟨third, fourth, release, last, before, out, trace, ret, step, link, restored, result,
    kept⟩ :=
    finishAtMain (after.after unchanged) (.inr loc) leaving stack ptrNz span words data endPtr
      (calls.2 _ _ payload header loc)
  rw [Payload, ite_eq_right byte] at release
  have all : Tokenizer.Keeps live (report s.mem (r 15) (finalCode ok)) out.mem := by
    rw [finalCode, ← written]
    exact fun x h => (kept x h).trans (unchanged x h)
  refine ⟨start, first, second, third, fourth, path, dest, payload, header, release, last,
    before, out, trace, ret, step, link, restored, result, ?_, all⟩
  intro present
  rw [all.read (slot present).2.1, report, ite_eq_right present, readLE_store32]

end BtcLean.Impl.ISA.RV64.Verify
