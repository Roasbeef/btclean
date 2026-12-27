import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectCall
import BtcLean.Impl.ISA.RV64.Chain.FormatLibrary
import BtcLean.Impl.ISA.RV64.Chain.SinceGone
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
# The contract of the printing calls of the rejections

The functions of the log use locks, files and the streams of the C++ library, so they stay outside
the proof. The contract promises that they come back and change only their stack and memory that the
caller does not use. `ToString` builds one string and `_` two, and the contract says nothing about
their texts.
`FatalError` puts the state of the block into the mode for errors and returns false.

Checked claims:

* `rejectLibrary_live`: the contract has a reply for every admitted call.
* `leads_write`, `leads_stateString`, `leads_translate`, `leads_fatal`: the calls.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry Data)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}

/-- What the function `f` may do. -/
def RejectCall.Effect (H : Heap (Data p)) (s t : State) (f : RejectCall) : Prop :=
  match f with
  | .state =>
    Since H [] [(s.regs 10, 32), (s.regs 2 - 16384#64, 16384)] 4 s.mem t.mem ∧
      ∃ n bs, StringAt p H (s.regs 10) n bs t.mem ∧ ∀ q ∈ bs, Unused H s.mem q
  | .translate =>
    Since H [] [(s.regs 10, 64), (s.regs 2 - 16384#64, 16384)] 8 s.mem t.mem ∧
      ∃ n bs k cs, n + 1 ≤ 57344 ∧ k + 1 ≤ 57344 ∧ StringAt p H (s.regs 10) n bs t.mem ∧
        StringAt p H (s.regs 10 + 32#64) k cs t.mem ∧ (∀ q ∈ bs ++ cs, Unused H s.mem q) ∧
          ∀ q ∈ bs, ∀ z ∈ cs, Apart q z
  | .fatal =>
    Since H [] [(s.regs 11, 4), (s.regs 2 - 16384#64, 16384)] 4 s.mem t.mem ∧
      readLE t.mem (s.regs 11) 4 = 2#64 ∧ t.regs 10 = 0#64
  | _ => Since H [] [(s.regs 2 - 16384#64, 16384)] 4 s.mem t.mem

/-- The contract. Each function may use 16 KiB of the stack. -/
def rejectLibrary (H : Heap (Data p)) : Library where
  ready s := AbiEntry p 16384 s ∧ ∃ f : RejectCall, s.pc = f.base ∧ f.Arguments p H s.regs s.mem ∧
    H.Owned s.mem (s.regs 2 - 16384#64) 16384 ∧ ∃ k, H.room s.mem (k + 8)
  reply s t := Back s t ∧ ∀ f : RejectCall, s.pc = f.base → f.Effect H s t

/-- The addresses are different. -/
private theorem base_injective : Function.Injective RejectCall.base := by
  intro f g same
  cases f <;> cases g <;> first | rfl | exact absurd same (by decide)

/-- Every admitted call has a reply. -/
theorem rejectLibrary_live (H : Heap (Data p)) (s : State) (h : (rejectLibrary H).ready s) :
    ∃ t, (rejectLibrary H).reply s t := by
  obtain ⟨_, f, at_, arguments, stack, -⟩ := h
  have only (g : RejectCall) (same : s.pc = g.base) : g = f :=
    base_injective (same.symm.trans at_)
  have still : Since H [] [(s.regs 2 - 16384#64, 16384)] 4 s.mem s.mem :=
    (Since.refl.wide fun _ mem => by simp at mem).less (by decide)
  suffices ∃ t, Back s t ∧ f.Effect H s t by
    obtain ⟨t, back, effect⟩ := this
    exact ⟨t, back, fun g same => only g same ▸ effect⟩
  have back (heap : Memory) (x : Word) :
      Back s ⟨s.regs 1, fun j => if j = 10 then x else s.regs j, heap⟩ :=
    ⟨rfl, rfl, fun j mem => ite_eq_right (by rintro rfl; revert mem; decide)⟩
  have same (heap : Memory) : Back s ⟨s.regs 1, s.regs, heap⟩ := ⟨rfl, rfl, fun _ _ => rfl⟩
  cases f
  case state =>
    obtain ⟨object, taken, gap, -⟩ := arguments
    obtain ⟨one, step, string⟩ := empty_string taken
    dsimp only [RejectCall.Effect]
    refine ⟨_, same one, (step.parts (by simpa using .inl .refl)).less (by decide), 0, [], string,
      by simp⟩
  case translate =>
    obtain ⟨object, taken, gap⟩ := arguments
    have low : H.Owned s.mem (s.regs 10) 32 := by
      have := taken.field 0 32 (by decide)
      rwa [BitVec.add_zero] at this
    obtain ⟨one, first, string⟩ := empty_string low
    have second : H.Owned one (s.regs 10 + 32#64) 32 :=
      first.owned (taken.field 32 32 (by decide))
    obtain ⟨two, next, other⟩ := empty_string second
    have apart : Apart (s.regs 10 + 32#64, 32) (s.regs 10, 32) := by region
    have kept := string.past next (first.owned low) (List.forall_mem_singleton.mpr apart)
      (by simp) (by simp)
    dsimp only [RejectCall.Effect]
    refine ⟨_, same two, ?_, 0, [], 0, [], by decide, by decide, kept, other, by simp, by simp⟩
    have low' : Since H [] [(s.regs 10, 64), (s.regs 2 - 16384#64, 16384)] 0 s.mem one :=
      first.parts (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, forall_eq]
        exact .inl (by region))
    have high : Since H [] [(s.regs 10, 64), (s.regs 2 - 16384#64, 16384)] 0 one two :=
      next.parts (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, forall_eq]
        exact .inl (by region))
    exact (low'.follow high).less (by decide)
  case fatal =>
    obtain ⟨object, taken, gap, -⟩ := arguments
    have stores : Changes [(s.regs 11, 4)] s.mem (storeLE 4 s.mem (s.regs 11) 2#64) := by region
    dsimp only [RejectCall.Effect]
    refine ⟨_, back (storeLE 4 s.mem (s.regs 11) 2#64) 0#64, ?_, ?_, rfl⟩
    · have step : Since H [] [(s.regs 11, 4)] 0 s.mem (storeLE 4 s.mem (s.regs 11) 2#64) :=
        .changes stores (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
          have := taken.field 0 4 (by decide)
          rwa [BitVec.add_zero] at this)
      exact (step.parts (by simp [Part.refl])).less (by decide)
    · rv_fact
      decide
  all_goals exact ⟨_, same s.mem, still⟩

/-- A call of one of the functions. -/
private theorem call (f : RejectCall) (cover : lib.Covers (rejectLibrary H))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (stackTaken : H.Owned m (r 2 - 16384#64) 16384) (room : ∃ k, H.room m (k + 8))
    (arguments : f.Arguments p H r m) :
    Leads p lib ⟨f.base, r, m⟩ fun t =>
      Back ⟨f.base, r, m⟩ t ∧ f.Effect H ⟨f.base, r, m⟩ t := by
  have entry : AbiEntry p 16384 ⟨f.base, r, m⟩ := by
    refine ⟨?_, link, stack.read, stack.write⟩
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
    omega
  obtain ⟨ready, live, allowed⟩ :=
    cover ⟨f.base, r, m⟩ ⟨entry, f, rfl, arguments, stackTaken, room⟩
  exact .call ready live fun t reply => .done ⟨(allowed t reply).1, (allowed t reply).2 f rfl⟩

/-- A call that writes a message. -/
theorem leads_write (f : RejectCall) (quiet : f.writes = true)
    (cover : lib.Covers (rejectLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (stackTaken : H.Owned m (r 2 - 16384#64) 16384) (room : ∃ k, H.room m (k + 8))
    (arguments : f.Arguments p H r m) :
    Leads p lib ⟨f.base, r, m⟩
      (Handed H ⟨f.base, r, m⟩ [(r 2 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 2 - 16384#64, 16384)] 4 m heap) := by
  refine (call f cover link stack stackTaken room arguments).mono ?_
  rintro t ⟨back, effect⟩
  have step : Since H [] [(r 2 - 16384#64, 16384)] 4 m t.mem := by
    cases f <;> first | exact effect | exact absurd quiet (by decide)
  exact ⟨back, step.keeps, step⟩

/-- A call of `ToString` for the state. -/
theorem leads_stateString (cover : lib.Covers (rejectLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (stackTaken : H.Owned m (r 2 - 16384#64) 16384) (room : ∃ k, H.room m (k + 8))
    (arguments : RejectCall.state.Arguments p H r m) :
    Leads p lib ⟨RejectCall.state.base, r, m⟩
      (Handed H ⟨RejectCall.state.base, r, m⟩ [(r 10, 32), (r 2 - 16384#64, 16384)]
        fun _ heap => Since H [] [(r 10, 32), (r 2 - 16384#64, 16384)] 4 m heap ∧
          ∃ n bs, StringAt p H (r 10) n bs heap ∧ ∀ q ∈ bs, Unused H m q) := by
  refine (call .state cover link stack stackTaken room arguments).mono ?_
  rintro t ⟨back, effect⟩
  exact ⟨back, effect.1.keeps, effect⟩

/-- A call of `_`. -/
theorem leads_translate (cover : lib.Covers (rejectLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (stackTaken : H.Owned m (r 2 - 16384#64) 16384) (room : ∃ k, H.room m (k + 8))
    (arguments : RejectCall.translate.Arguments p H r m) :
    Leads p lib ⟨RejectCall.translate.base, r, m⟩
      (Handed H ⟨RejectCall.translate.base, r, m⟩ [(r 10, 64), (r 2 - 16384#64, 16384)]
        fun _ heap => Since H [] [(r 10, 64), (r 2 - 16384#64, 16384)] 8 m heap ∧
          ∃ n bs k cs, n + 1 ≤ 57344 ∧ k + 1 ≤ 57344 ∧ StringAt p H (r 10) n bs heap ∧
            StringAt p H (r 10 + 32#64) k cs heap ∧ (∀ q ∈ bs ++ cs, Unused H m q) ∧
              ∀ q ∈ bs, ∀ z ∈ cs, Apart q z) := by
  refine (call .translate cover link stack stackTaken room arguments).mono ?_
  rintro t ⟨back, effect⟩
  exact ⟨back, effect.1.keeps, effect⟩

/-- A call of `FatalError` with a state that has a rejection. -/
theorem leads_fatal (cover : lib.Covers (rejectLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (stackTaken : H.Owned m (r 2 - 16384#64) 16384) (room : ∃ k, H.room m (k + 8))
    (arguments : RejectCall.fatal.Arguments p H r m) :
    Leads p lib ⟨RejectCall.fatal.base, r, m⟩
      (Handed H ⟨RejectCall.fatal.base, r, m⟩ [(r 11, 4), (r 2 - 16384#64, 16384)]
        fun q heap => Since H [] [(r 11, 4), (r 2 - 16384#64, 16384)] 4 m heap ∧
          readLE heap (r 11) 4 = 2#64 ∧ q 10 = 0#64) := by
  refine (call .fatal cover link stack stackTaken room arguments).mono ?_
  rintro t ⟨back, effect⟩
  exact ⟨back, effect.1.keeps, effect⟩

end BtcLean.Impl.ISA.RV64.Chain
