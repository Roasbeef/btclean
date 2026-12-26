import BtcLean.Impl.ISA.RV64.BuildWitnessRefusal
import BtcLean.Impl.ISA.RV64.EngineNested
import BtcLean.Impl.ISA.RV64.EngineUnexpected

/-!
  # NewEngine passes on the error of its witness helper on RV64

  Checked claims:
  * The error of `buildWitnessProgram` reaches the caller of the constructor, with a nil
    engine.
  * The caller's registers and all live bytes outside the frame are unchanged.
  * The earlier theorem for an output that is not P2SH is a case of these refusals.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64.BuildWitness (Refusal ViaRefusal)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp b : Word} {n : Nat} {s t : State} {k : Refusal}

/-- NewEngine has returned a nil engine and the error `k`. A caller that starts the
engine only without an error gets `verdict`. -/
def RefusedWith (k : Refusal) (live : Word → Prop) (m : Memory) (r : Nat → Word) (sp : Word)
    (verdict : Bool) (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
  t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 ≠ 0 ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
  DisjointRead sp 296 (t.regs 12) 24 ∧
  Spend.ErrorAt t.mem (t.regs 12) k.code k.text k.size ∧ Preserved live sp 296 m t.mem ∧
  ∀ execute : Word → Bool, (if t.regs 11 = 0 then execute (t.regs 10) else false) = verdict

/-- After the four allocations the runtime has answered no request, or the requests of
`canonicalDataPushScript` for a short push. -/
def Rest (p : Permissions) (respond : State → Option State) (sp : Word) (r : Nat → Word)
    (s t : State) : Prop :=
  s = t ∨ ∃ src n, n ≤ 42 ∧ PushAnswers p respond sp r src n s t

/-- NewEngine refuses the spend with the error `k`. The runtime answers four
allocations, the requests of `canonicalDataPushScript` if it is called, and one request to
copy the error. -/
def Refuses (k : Refusal) (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp : Word) (r : Nat → Word) (m : Memory) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s u t, ViaStacks p live respond sp vm pair main alt r m s ∧
    Rest p respond sp r s u ∧ ViaRefusal k p respond sp u t ∧
    Returns p t (RefusedWith k live m r sp verdict)

/-- The runtime can copy the error of the witness helper. This holds after the four
allocations, and also after the requests of `canonicalDataPushScript` for a short push. -/
def RefusalRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp : Word) (r : Nat → Word) (m : Memory) : Prop :=
  ∀ vm pair main alt s u, ViaStacks p live respond sp vm pair main alt r m s →
    Rest p respond sp r s u → Runtime p respond (BuildWitness.protect live sp) u

/-- When `buildWitnessProgram` has returned an error, NewEngine returns it. -/
theorem refuse (env : Setup p live sp m) (stack : r 2 = sp + 200) (even : r 1 &&& ~~~1 = r 1)
    (link : s.regs 1 = btcdRV64NewEngineBase + 1278) (thread : s.regs 27 = r 27)
    (saved : readLE s.mem sp 8 = r 1) (kept : Preserved live sp 296 m s.mem)
    (free : ∀ a j, Span live a j → DisjointRead sp 296 a j → DisjointRead b n a j)
    (ret : Returns p t (BuildWitness.Refused k live sp b n s)) :
    Returns p t (RefusedWith k live m r sp false) := by
  obtain ⟨before, ⟨_, regs, out⟩, trace, _, step, back, top, tls, tab, data, table, apart, value,
    older, keep⟩ := ret
  dsimp only at back top tls tab data table apart value older keep
  rw [link] at back
  subst back
  have stable : Preserved live sp 296 m out := fun a j alive gap =>
    (keep a j alive (free a j alive gap)).trans (kept a j alive gap)
  have image := (env.after stable).engine
  have slot : DataAccess p.readable sp 8 :=
    ⟨env.aligned, by simpa using env.read.field 0 8 (by decide)⟩
  obtain ⟨last, u, path, ret, step', dest, rsp, g, mem, nil, iface, ptr⟩ :=
    leaveWitness image.1 image.2.1 top (older.trans saved) even slot (by rw [tab]; decide)
  refine ⟨last, u, (trace.tail step).trans path, ret, step', ?_⟩
  unfold RefusedWith
  rw [ptr, mem, iface, tab]
  exact ⟨dest, rsp.trans stack.symm, g.trans (tls.trans thread), nil, rfl, data, table, apart,
    value, stable, fun _ => ite_eq_right (by decide)⟩

/-- The earlier theorem on an unexpected witness is a case of the refusals. -/
theorem UnexpectedRun.refuses (h : UnexpectedRun p live respond sp r m) :
    Refuses .unexpected p live respond sp r m false := by
  obtain ⟨vm, pair, main, alt, s, u, before, t, path, box, trace, -, step, -, last, v, trace',
    ret, step', pc, top, tls, nil, tab, data, table, apart, value, kept⟩ := h
  obtain ⟨cut, call, entry, test, run, at_, mapped, text, back, rsp, -, ty, arg, args, fields,
    answer⟩ := box
  have first := test.trace
  rw [← entry] at first
  refine ⟨vm, pair, main, alt, s, s, u, path, .inl rfl, ⟨call, first.trans run, at_, mapped, text,
    back, rsp, ty, arg, args, fields, answer⟩, last, v, (trace.tail step).trans trace', ret, step',
    pc, top, tls, nil, tab, data, table, apart, value, kept, fun _ => ?_⟩
  rw [tab]
  exact ite_eq_right (by decide)

end BtcLean.Impl.ISA.RV64.NewEngine
