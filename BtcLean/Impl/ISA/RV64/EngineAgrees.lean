import BtcLean.Impl.ISA.RV64.EngineDecides
import BtcLean.Impl.ISA.RV64.EngineRefusesParse

/-!
  # Runs of NewEngine with the answers of the Go runtime on RV64

  The theorems on NewEngine name each request to the runtime and each answer. This file
  forgets the names. A run is a finite list of instructions of the binary and of answers of
  the runtime at the first instruction of one of six runtime functions.

  Checked claims:
  * Every path in the theorems on NewEngine is such a run.
  * All outcomes of NewEngine have one short common statement: a run returns an error and the
    verdict is false, or a run returns an engine for which Execute gives the verdict.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.BuildWitness (Refusal ViaRefusal)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The Go runtime functions that NewEngine and its callees call. -/
def runtimeEntries : List Word :=
  [btcdRV64NewObjectBase, btcdRV64MakeSliceBase, btcdRV64GrowSliceBase, btcdRV64MemmoveBase,
    btcdRV64ConcatString4Base, btcdRV64ConvTBase]

/-- One step: a checked instruction, or an answer of the runtime at the first instruction of
one of its functions. -/
def Moves (p : Permissions) (respond : State → Option State) (s t : State) : Prop :=
  CheckedStep p s t ∨ s.pc ∈ runtimeEntries ∧ respond s = some t

/-- A finite run. -/
abbrev Mixed (p : Permissions) (respond : State → Option State) : State → State → Prop :=
  Relation.ReflTransGen (Moves p respond)

/-- NewEngine has returned a nil engine and an error. -/
def Failed (r : Nat → Word) (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 ≠ 0

/-- NewEngine has returned an engine and a nil error. -/
def Opened (r : Nat → Word) (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 ≠ 0 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0

/-- NewEngine and Execute give `verdict` to a caller that accepts a spend exactly if both
return nil errors. NewEngine starts with the registers `r` and the memory `m`. -/
def Agrees (p : Permissions) (lib : Library) (respond : State → Option State) (r : Nat → Word)
    (m : Memory) (old : Word) (verdict : Bool) : Prop :=
  (∃ t, Mixed p respond ⟨btcdRV64NewEngineBase, r, m⟩ t ∧ Failed r t ∧ verdict = false) ∨
    ∃ t, Mixed p respond ⟨btcdRV64NewEngineBase, r, m⟩ t ∧ Opened r t ∧
      ∀ ra, Served p lib (Judged r old ra verdict) (invoke t ra)

variable {p : Permissions} {live protect : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {lib : Library} {m : Memory} {r : Nat → Word}
  {old g link typ ptr vm pair main alt b src data len cap : Word} {desc : Array (BitVec 8)}
  {n : Nat} {s t u : State} {bytes : List UInt8} {verdict : Bool} {post : State → Prop}
  {why : Tokenizer.PushFailure} {k : Refusal}

/-- Instructions alone are a run. -/
theorem Mixed.of_trace (run : CheckedTrace p s t) : Mixed p respond s t := by
  induction run with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.inl step)

/-- So is one answer. -/
theorem Mixed.answer (entry : s.pc ∈ runtimeEntries) (reply : respond s = some t) :
    Mixed p respond s t :=
  .single (.inr ⟨entry, reply⟩)

private theorem entry_mem {a : Word} (at_ : s.pc = a) (mem : a ∈ runtimeEntries) :
    s.pc ∈ runtimeEntries := at_ ▸ mem

private theorem via_object
    (via : ViaObject p live respond old g link typ desc n ptr s t) : Mixed p respond s t := by
  obtain ⟨a, b, run, call, reply, -, -, -, tail⟩ := via
  exact (Mixed.of_trace run).trans ((Mixed.answer (entry_mem call.1 (by decide)) reply).trans
    (Mixed.of_trace tail))

private theorem via_stack (via : ViaStack p live respond old g link n ptr s t) :
    Mixed p respond s t := by
  obtain ⟨a, b, run, call, reply, -, -, -, tail⟩ := via
  exact (Mixed.of_trace run).trans ((Mixed.answer (entry_mem call.1 (by decide)) reply).trans
    (Mixed.of_trace tail))

private theorem via_pair (via : ViaPair p live respond old vm pair r m t) :
    Mixed p respond ⟨btcdRV64NewEngineBase, r, m⟩ t := by
  obtain ⟨s, one, two⟩ := via
  exact (via_object one).trans (via_object two)

/-- The four allocations are a run. -/
theorem Mixed.of_stacks (via : ViaStacks p live respond old vm pair main alt r m t) :
    Mixed p respond ⟨btcdRV64NewEngineBase, r, m⟩ t := by
  obtain ⟨u, v, first, one, two⟩ := via
  exact (via_pair first).trans ((via_stack one).trans (via_stack two))

/-- The answers for the push of a redeem script are a run. -/
theorem Mixed.of_rest (h : Rest p respond old r s t) : Mixed p respond s t := by
  rcases h with rfl | ⟨src, n, -, a₁, b₁, a₂, b₂, a₃, b₃, run₁, one, eq₁, run₂, two, eq₂, run₃,
    three, eq₃, run₄⟩
  · exact .refl
  exact (Mixed.of_trace run₁).trans ((Mixed.answer (entry_mem one.1.1 (by decide)) eq₁).trans
    ((Mixed.of_trace run₂).trans ((Mixed.answer (entry_mem two.1.1 (by decide)) eq₂).trans
      ((Mixed.of_trace run₃).trans ((Mixed.answer (entry_mem three.1.1 (by decide)) eq₃).trans
        (Mixed.of_trace run₄))))))

private theorem via_error (via : Next.ViaError p respond why s t) : Mixed p respond s t := by
  obtain ⟨a, b, one, -, eq₁, -, run, two, -, -, -, -, -, eq₂⟩ := via
  exact (Mixed.answer (entry_mem one (by decide)) eq₁).trans ((Mixed.of_trace run).trans
    (Mixed.answer (entry_mem two (by decide)) eq₂))

/-- The rest of a function up to its return is a run. -/
theorem Mixed.of_returns (first : Mixed p respond s t) (h : Returns p t post) :
    ∃ u, Mixed p respond s u ∧ post u := by
  obtain ⟨before, after, run, -, step, done⟩ := h
  exact ⟨after, first.trans ((Mixed.of_trace run).tail (.inl step)), done⟩

private theorem table_ne : btcdRV64ErrorITabBase ≠ 0 := by decide

/-- The witness rule refuses the spend. -/
theorem Refuses.agrees (h : Refuses k p live respond old r m verdict) :
    Agrees p lib respond r m old verdict := by
  obtain ⟨vm, pair, main, alt, s, u, t, via, rest, ⟨call, run, at_, -, -, -, -, -, -, -, -, reply⟩,
    ret⟩ := h
  obtain ⟨v, run', pc, sp, tls, nil, tab, -, -, -, -, -, skip⟩ :=
    Mixed.of_returns ((Mixed.of_stacks via).trans ((Mixed.of_rest rest).trans
      ((Mixed.of_trace run).trans (Mixed.answer (entry_mem at_ (by decide)) reply)))) ret
  have some' : v.regs 11 ≠ 0 := tab ▸ table_ne
  exact .inl ⟨v, run', ⟨pc, sp, tls, nil, some'⟩,
    (skip fun _ => true).symm.trans (ite_eq_right some')⟩

/-- The input script of a P2SH spend is not push-only. -/
theorem RejectedPush.agrees (h : RejectedPush p live respond old m r data cap bytes verdict) :
    Agrees p lib respond r m old verdict := by
  obtain ⟨vm, s, t, u, ⟨first, -⟩, scan, -, ⟨call, run, at_, -, -, -, -, -, -, -, reply⟩, ret⟩ := h
  have middle : Mixed p respond s t := by
    rcases scan with run | ⟨_, _, _, _, _, _, -, run₁, -, -, -, -, run₂, err, run₃⟩
    · exact Mixed.of_trace run
    exact (Mixed.of_trace run₁).trans ((Mixed.of_trace run₂).trans ((via_error err).trans
      (Mixed.of_trace run₃)))
  obtain ⟨v, run', pc, sp, tls, nil, tab, -, -, -, -, -, skip⟩ :=
    Mixed.of_returns ((via_object first).trans (middle.trans ((Mixed.of_trace run).trans
      (Mixed.answer (entry_mem at_ (by decide)) reply)))) ret
  have some' : v.regs 11 ≠ 0 := tab ▸ table_ne
  exact .inl ⟨v, run', ⟨pc, sp, tls, nil, some'⟩,
    (skip fun _ => true).symm.trans (ite_eq_right some')⟩

/-- A script ends inside a push. -/
theorem RejectedParse.agrees
    (h : RejectedParse p live protect respond old r m data bytes verdict) :
    Agrees p lib respond r m old verdict := by
  obtain ⟨vm, pair, _, _, _, active, s, u, -, first, -, run, -, err, ret⟩ := h
  obtain ⟨v, run', pc, sp, tls, nil, -, some', -, skip⟩ :=
    Mixed.of_returns ((via_pair first).trans ((Mixed.of_trace run).trans (via_error err))) ret
  exact .inl ⟨v, run', ⟨pc, sp, tls, nil, some'⟩,
    (skip fun _ => true).symm.trans (ite_eq_right some')⟩

/-- Execute runs with the new engine. The answers of the runtime after the allocations must
be a run. -/
theorem Runs.agrees
    (h : Runs p lib live respond (Rest p respond old r) m r old data len cap verdict) :
    Agrees p lib respond r m old verdict := by
  obtain ⟨hash, g, vm, pair, main, alt, s, ret, runs⟩ := h
  have regs := ret.registers
  obtain ⟨mid, before, model, via, rest, -, step, ⟨-, -, -, -, some', -⟩, -⟩ := ret
  exact .inr ⟨s, ((Mixed.of_stacks via).trans (Mixed.of_rest rest)).tail (.inl step),
    ⟨regs.1, regs.2.1, regs.2.2.1, by rw [regs.2.2.2.1]; exact some', regs.2.2.2.2⟩, runs⟩

/-- Both scripts are empty. -/
theorem Mixed.rejected (run : CheckedTrace p ⟨btcdRV64NewEngineBase, r, m⟩ s)
    (at_ : s.pc = btcdRV64ConvTBase) (reply : respond s = some t)
    (ret : Returns p t (Rejected protect m r old verdict)) :
    Agrees p lib respond r m old verdict := by
  obtain ⟨v, run', pc, sp, tls, nil, tab, -, -, -, -, -, skip⟩ :=
    Mixed.of_returns
      ((Mixed.of_trace run).trans (Mixed.answer (entry_mem at_ (by decide)) reply)) ret
  have some' : v.regs 11 ≠ 0 := tab ▸ table_ne
  exact .inl ⟨v, run', ⟨pc, sp, tls, nil, some'⟩,
    (skip fun _ => true).symm.trans (ite_eq_right some')⟩

end BtcLean.Impl.ISA.RV64.NewEngine
