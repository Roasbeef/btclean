import BtcLean.Impl.ISA.RV64.EngineDecides
import BtcLean.Impl.ISA.RV64.EngineRefusesLong
import BtcLean.Impl.ISA.RV64.EngineRefusesParse

/-!
  # Runs of NewEngine with the answers of the Go runtime on RV64

  The theorems on NewEngine name each request to the runtime and each answer. This file
  forgets the names. The runtime becomes a library with six functions and the method that the caller
  gives, so that the statements
  on NewEngine and on Execute use one notion of a run: checked instructions of the binary, and
  every answer that the library allows.

  Checked claims:
  * Every path in the theorems on NewEngine is such a run.
  * All outcomes of NewEngine have one short common statement: NewEngine returns an error and
    the verdict is false, or it returns an engine for which Execute gives the verdict.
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

/-- The runtime of NewEngine as a library: it answers at the first instruction of each of these
functions, and of the functions `more`. -/
def answers (respond : State → Option State) (more : List Word) : Library where
  ready s := s.pc ∈ runtimeEntries ++ more
  reply s t := respond s = some t

/-- A run from `s` goes on from `t`. -/
def Leads (p : Permissions) (respond : State → Option State) (more : List Word) (s t : State) : Prop
  :=
  ∀ post : State → Prop, Served p (answers respond more) post t → Served p (answers respond more)
  post s

/-- NewEngine has returned a nil engine and an error. -/
def Failed (r : Nat → Word) (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 ≠ 0

/-- NewEngine has returned an engine and a nil error. -/
def Opened (r : Nat → Word) (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 ≠ 0 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0

/-- NewEngine and Execute give `verdict` to a caller that accepts a spend exactly if both
return nil errors. NewEngine starts with the registers `r` and the memory `m`. The caller
gives code at the addresses `more`. -/
def Agrees (p : Permissions) (lib : Library) (respond : State → Option State) (more : List Word)
    (r : Nat → Word) (m : Memory) (old : Word) (verdict : Bool) : Prop :=
  Served p (answers respond more) (fun t => Failed r t ∧ verdict = false ∨
    Opened r t ∧ ∀ ra, Served p lib (Judged r old ra verdict) (invoke t ra))
    ⟨btcdRV64NewEngineBase, r, m⟩

variable {p : Permissions} {live protect : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {lib : Library} {m : Memory} {r : Nat → Word}
  {old g link typ ptr vm pair main alt b src data len cap : Word} {desc : Array (BitVec 8)}
  {n : Nat} {s t u : State} {bytes : List UInt8} {verdict : Bool} {post : State → Prop}
  {why : Tokenizer.PushFailure} {k : Refusal} {more : List Word} {count row method out : Word}

/-- One run after another. -/
theorem Leads.trans (one : Leads p respond more s t) (two : Leads p respond more t u) :
    Leads p respond more s u := fun post h => one post (two post h)

/-- Checked instructions. -/
theorem Leads.of_trace (run : CheckedTrace p s t) : Leads p respond more s t := fun _ h => .code run
    h

/-- One answer. -/
theorem Leads.answer (entry : s.pc ∈ runtimeEntries ++ more) (reply : respond s = some t) :
    Leads p respond more s t := fun _ h =>
  .call entry ⟨t, reply⟩ fun u same => by
    obtain rfl := Option.some.inj (reply.symm.trans same)
    exact h

private theorem entry_mem {a : Word} (at_ : s.pc = a) (mem : a ∈ runtimeEntries) :
    s.pc ∈ runtimeEntries ++ more := List.mem_append_left _ (at_ ▸ mem)

private theorem via_object
    (via : ViaObject p live respond old g link typ desc n ptr s t) : Leads p respond more s t := by
  obtain ⟨a, b, run, call, reply, -, -, -, tail⟩ := via
  exact (Leads.of_trace run).trans ((Leads.answer (entry_mem call.1 (by decide)) reply).trans
    (Leads.of_trace tail))

private theorem via_stack (via : ViaStack p live respond old g link n ptr s t) :
    Leads p respond more s t := by
  obtain ⟨a, b, run, call, reply, -, -, -, tail⟩ := via
  exact (Leads.of_trace run).trans ((Leads.answer (entry_mem call.1 (by decide)) reply).trans
    (Leads.of_trace tail))

private theorem via_pair (via : ViaPair p live respond old vm pair r m t) :
    Leads p respond more ⟨btcdRV64NewEngineBase, r, m⟩ t := by
  obtain ⟨s, one, two⟩ := via
  exact (via_object one).trans (via_object two)

/-- The four allocations are a run. -/
theorem Leads.of_stacks (via : ViaStacks p live respond old vm pair main alt r m t) :
    Leads p respond more ⟨btcdRV64NewEngineBase, r, m⟩ t := by
  obtain ⟨u, v, first, one, two⟩ := via
  exact (via_pair first).trans ((via_stack one).trans (via_stack two))

/-- The answers for the push of a redeem script are a run. -/
theorem Leads.of_rest (h : Rest p respond old r s t) : Leads p respond more s t := by
  rcases h with rfl | ⟨src, n, -, a₁, b₁, a₂, b₂, a₃, b₃, run₁, one, eq₁, run₂, two, eq₂, run₃,
    three, eq₃, run₄⟩
  · exact fun _ h => h
  exact (Leads.of_trace run₁).trans ((Leads.answer (entry_mem one.1.1 (by decide)) eq₁).trans
    ((Leads.of_trace run₂).trans ((Leads.answer (entry_mem two.1.1 (by decide)) eq₂).trans
      ((Leads.of_trace run₃).trans ((Leads.answer (entry_mem three.1.1 (by decide)) eq₃).trans
        (Leads.of_trace run₄))))))

private theorem via_error (via : Next.ViaError p respond why s t) : Leads p respond more s t := by
  obtain ⟨a, b, one, -, eq₁, -, run, two, -, -, -, -, -, eq₂⟩ := via
  exact (Leads.answer (entry_mem one (by decide)) eq₁).trans ((Leads.of_trace run).trans
    (Leads.answer (entry_mem two (by decide)) eq₂))

/-- The rest of a function up to its return is a run. -/
theorem Leads.of_returns (first : Leads p respond more s t) (h : Returns p t post) :
    ∃ u, Leads p respond more s u ∧ post u := by
  obtain ⟨before, after, run, -, step, done⟩ := h
  exact ⟨after, first.trans (Leads.of_trace (run.tail step)), done⟩

private theorem table_ne : btcdRV64ErrorITabBase ≠ 0 := by decide

/-- The witness rule refuses the spend. -/
theorem Refuses.agrees (h : Refuses k p live respond old r m verdict) :
    Agrees p lib respond more r m old verdict := by
  obtain ⟨vm, pair, main, alt, s, u, t, via, rest, ⟨call, run, at_, -, -, -, -, -, -, -, -, reply⟩,
    ret⟩ := h
  obtain ⟨v, run', pc, sp, tls, nil, tab, -, -, -, -, -, skip⟩ :=
    Leads.of_returns ((Leads.of_stacks via).trans ((Leads.of_rest rest).trans
      ((Leads.of_trace run).trans (Leads.answer (entry_mem at_ (by decide)) reply)))) ret
  have some' : v.regs 11 ≠ 0 := tab ▸ table_ne
  exact run' _ (.done (.inl ⟨⟨pc, sp, tls, nil, some'⟩,
    (skip fun _ => true).symm.trans (ite_eq_right some')⟩))

/-- The input script of a P2SH spend is not push-only. -/
theorem RejectedPush.agrees (h : RejectedPush p live respond old m r data cap bytes verdict) :
    Agrees p lib respond more r m old verdict := by
  obtain ⟨vm, s, t, u, ⟨first, -⟩, scan, -, ⟨call, run, at_, -, -, -, -, -, -, -, reply⟩, ret⟩ := h
  have middle : Leads p respond more s t := by
    rcases scan with run | ⟨_, _, _, _, _, _, -, run₁, -, -, -, -, run₂, err, run₃⟩
    · exact Leads.of_trace run
    exact (Leads.of_trace run₁).trans ((Leads.of_trace run₂).trans ((via_error err).trans
      (Leads.of_trace run₃)))
  obtain ⟨v, run', pc, sp, tls, nil, tab, -, -, -, -, -, skip⟩ :=
    Leads.of_returns ((via_object first).trans (middle.trans ((Leads.of_trace run).trans
      (Leads.answer (entry_mem at_ (by decide)) reply)))) ret
  have some' : v.regs 11 ≠ 0 := tab ▸ table_ne
  exact run' _ (.done (.inl ⟨⟨pc, sp, tls, nil, some'⟩,
    (skip fun _ => true).symm.trans (ite_eq_right some')⟩))

/-- A script ends inside a push. -/
theorem RejectedParse.agrees
    (h : RejectedParse p live protect respond old r m data bytes verdict) :
    Agrees p lib respond more r m old verdict := by
  obtain ⟨vm, pair, _, _, _, active, s, u, -, first, -, run, -, err, ret⟩ := h
  obtain ⟨v, run', pc, sp, tls, nil, -, some', -, skip⟩ :=
    Leads.of_returns ((via_pair first).trans ((Leads.of_trace run).trans (via_error err))) ret
  exact run' _ (.done (.inl ⟨⟨pc, sp, tls, nil, some'⟩,
    (skip fun _ => true).symm.trans (ite_eq_right some')⟩))

/-- A script has more than 10,000 bytes. -/
theorem RejectedLong.agrees (h : RejectedLong p live respond old r m verdict) :
    Agrees p lib respond more r m old verdict := by
  obtain ⟨vm, pair, s, t, path, at_, -, -, -, -, -, -, -, reply, ret⟩ := h
  obtain ⟨v, run', pc, sp, tls, nil, tab, -, -, -, -, -, skip⟩ :=
    Leads.of_returns ((via_pair path).trans (Leads.answer (entry_mem at_ (by decide)) reply)) ret
  have some' : v.regs 11 ≠ 0 := tab ▸ table_ne
  exact run' _ (.done (.inl ⟨⟨pc, sp, tls, nil, some'⟩,
    (skip fun _ => true).symm.trans (ite_eq_right some')⟩))

/-- The answers for the spent outputs are a run. -/
theorem Leads.of_sourced (mem : method &&& ~~~1 ∈ more)
    (h : Sourced p live respond old m r count row method out s t) : Leads p respond more s t := by
  obtain ⟨q, vm, pair, main, alt, u, v, first, ⟨a₁, b₁, run₁, one, eq₁, -, -, -, run₂⟩,
    ⟨a₂, b₂, run₃, two, eq₂, -, -, run₄⟩⟩ := h
  exact (Leads.of_rest first).trans ((Leads.of_trace run₁).trans
    ((Leads.answer (entry_mem one.1 (by decide)) eq₁).trans ((Leads.of_trace run₂).trans
      ((Leads.of_trace run₃).trans ((Leads.answer (List.mem_append_right _ (two.1 ▸ mem))
        eq₂).trans (Leads.of_trace run₄))))))

/-- Execute runs with the new engine. The answers of the runtime after the allocations must
be a run. -/
theorem Runs.agrees (h : Runs p lib live respond rest m r old data len cap verdict)
    (leads : ∀ s t, rest s t → Leads p respond more s t) :
    Agrees p lib respond more r m old verdict := by
  obtain ⟨hash, g, vm, pair, main, alt, s, ret, runs⟩ := h
  have regs := ret.registers
  obtain ⟨mid, before, model, via, rest, -, step, ⟨-, -, -, -, some', -⟩, -⟩ := ret
  exact ((Leads.of_stacks via).trans (leads _ _ rest)).trans (Leads.of_trace (.single step))
    _ (.done (.inr ⟨⟨regs.1, regs.2.1, regs.2.2.1, by rw [regs.2.2.2.1]; exact some',
      regs.2.2.2.2⟩, runs⟩))

/-- Both scripts are empty. -/
theorem Leads.rejected (run : CheckedTrace p ⟨btcdRV64NewEngineBase, r, m⟩ s)
    (at_ : s.pc = btcdRV64ConvTBase) (reply : respond s = some t)
    (ret : Returns p t (Rejected protect m r old verdict)) :
    Agrees p lib respond more r m old verdict := by
  obtain ⟨v, run', pc, sp, tls, nil, tab, -, -, -, -, -, skip⟩ :=
    Leads.of_returns
      ((Leads.of_trace run).trans (Leads.answer (entry_mem at_ (by decide)) reply)) ret
  have some' : v.regs 11 ≠ 0 := tab ▸ table_ne
  exact run' _ (.done (.inl ⟨⟨pc, sp, tls, nil, some'⟩,
    (skip fun _ => true).symm.trans (ite_eq_right some')⟩))

end BtcLean.Impl.ISA.RV64.NewEngine
