import BtcLean.Impl.ISA.X86.BuildWitnessRefusal
import BtcLean.Impl.ISA.X86.EngineBuilt
import BtcLean.Impl.ISA.X86.EngineWitnessReject

/-!
  # btcd's NewEngine returns the error of buildWitnessProgram on x86-64

  Checked claims:
  * For each of the three witness errors, NewEngine returns no engine and the same
    error to its caller.
  * It keeps the live bytes of the caller outside its frame.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.BuildWitness (Refusal frame)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m model : Memory} {r : Nat → Word}
  {sp fs vm pair script len cap b : Word} {f : Flags} {n j : Nat} {s t : State} {k : Refusal}
  {verdict : Bool}

/-- NewEngine has returned a nil engine and the error `k`. A caller that starts the
engine only without an error gets `verdict`. -/
def RefusedWith (k : Refusal) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (sp fs : Word) (verdict : Bool) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = 0 ∧ t.regs 3 = btcdAMD64ErrorITabBase ∧ t.regs 1 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  DisjointRead sp 296 (t.regs 1) 24 ∧
  Spend.ErrorAt t.mem (t.regs 1) k.code k.text k.size ∧ Preserved live sp 296 m t.mem ∧
  ∀ execute : Word → Bool, (if t.regs 3 = 0 then execute (t.regs 0) else false) = verdict

/-- NewEngine refuses the spend with the error `k`. The runtime answers four
allocations, the requests of canonicalDataPushScript if it is called, and one request to
copy the error. -/
def Refuses (k : Refusal) (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s u t, ViaStacks p live respond sp fs vm pair main alt r f m s ∧
    Rest p respond s u ∧ BuildWitness.ViaRefused k p (witnessLive live sp) respond u t ∧
    Returns p t (RefusedWith k live m r sp fs verdict)

/-- The runtime can copy the error of the witness helper. This holds after the four
allocations, and also after the requests of canonicalDataPushScript for a short push. -/
def RefusalRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) : Prop :=
  ∀ vm pair main alt s u, ViaStacks p live respond sp fs vm pair main alt r f m s →
    Rest p respond s u → Runtime p respond (witnessLive live sp) u

/-- The copy of the error lies outside the frame of NewEngine. -/
private theorem outside {a : Word} (low : DisjointRead (frame sp) 296 a 24)
    (high : DisjointRead (sp + 72) 224 a 24) : DisjointRead sp 296 a 24 := by
  apply DisjointRead.flip
  intro i hi
  by_cases small : i < 72
  · have safe := low.flip (96 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc,
      show frame sp + 96#64 = sp from BuildWitness.link sp] at safe
    exact safe
  have safe := high.flip (i - 72) (by omega)
  rw [BitVec.add_assoc] at safe
  change _ ≤ (sp + (BitVec.ofNat 64 72 + _) - a).toNat at safe
  rw [← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : 72 ≤ i)] at safe
  exact safe

/-- When buildWitnessProgram has returned an error, NewEngine returns it. -/
theorem WitnessCall.refuse (call : WitnessCall sp fs vm r script len cap n s)
    (data : FrameData p live sp vm pair m r script len cap model s.mem)
    (env : Setup p live sp m) (area : Scratch live sp vm pair b j)
    (stack : r 4 = sp + 200) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (ret : BuildWitness.Refused k p (witnessLive live sp) sp b j s t) :
    Returns p t (RefusedWith k live m r sp fs false) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨dest, top, _, thread, segment, lo, hi, itab, nonzero, table, fields, keep,
    safe, storage⟩ := ret
  dsimp only at dest top thread segment lo hi itab nonzero table fields keep safe storage
  subst pc
  have after : Preserved live sp 296 s.mem out := fun a k h sep =>
    keep _ _ (witnessSpan sp h) (area.free a k h sep)
  have stable := data.kept.trans after
  have saved : Span live (sp + 192) 8 := by
    simpa [BitVec.add_assoc] using env.frame.field 120 8 (by decide)
  have link : Span live (sp + 200) 8 := by
    simpa [BitVec.add_assoc] using env.frame.field 128 8 (by decide)
  have bp := (keep _ _ (witnessSpan sp saved) (area.saved 192 8 (by decide) (by decide))).trans
    data.saved.bp
  have ra : readLE out (sp + 200) 8 = readLE m (r 4) 8 := by
    rw [stack]
    exact (keep _ _ (witnessSpan sp link) (area.saved 200 8 (by decide) (by decide))).trans
      data.saved.link
  have image := (env.after stable).engine
  obtain ⟨before, t, path, dec, step, addr, rsp, base, g, seg, l, h, mem, nil, ty, ptr⟩ :=
    rejectWitness (f := flags) (fs := tls) image.1 image.2.1 env.read top
      (by rw [itab]; decide) bp ra canonical
  refine ⟨before, t, path, dec, step, ?_⟩
  unfold RefusedWith
  rw [mem, ty, ptr, itab]
  exact ⟨addr, by rw [stack, BitVec.add_assoc]; exact rsp, base,
    g.trans (thread.trans call.2.2.2.1), seg.trans (segment.trans call.2.2.2.2.1),
    l.trans lo, h.trans hi, nil, rfl, nonzero, table,
    outside safe (storage.apart (witnessSpan sp env.frame)), fields,
    stable, fun _ => ite_eq_right (by decide)⟩

end BtcLean.Impl.ISA.X86.NewEngine
