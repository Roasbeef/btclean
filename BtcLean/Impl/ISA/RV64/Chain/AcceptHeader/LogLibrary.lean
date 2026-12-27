import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.LogSite
import BtcLean.Impl.ISA.RV64.Chain.FormatLibrary
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The contract of the log in Core on RV64

  The functions of the log use locks, files and the streams of the C++ library, so they stay
  outside the proof. The contract allows any answer to a question. It promises a string when
  the function builds one, and says nothing about its text.

  The functions may request blocks and return them. They change their stack and memory that
  the caller does not use, such as the state of the log.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_log`, `leads_tell`, `leads_print`: the calls.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry Data)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {log c : Word} {m : Memory}
  {r : Nat → Word}

/-- What the function `f` may do. -/
def LogCall.Effect (H : Heap (Data p)) (log : Word) (s t : State) (f : LogCall) : Prop :=
  if f.builds then
    Since H [] [(s.regs 10, 32), (s.regs 2 - 16384#64, 16384)] 4 s.mem t.mem ∧
      ∃ n bs, n + 1 ≤ 2 ^ 20 ∧ StringAt p H (s.regs 10) n bs t.mem ∧ ∀ q ∈ bs, Unused H s.mem q
  else Since H [] [(s.regs 2 - 16384#64, 16384)] 4 s.mem t.mem ∧ (f = .log → t.regs 10 = log)

/-- The contract. Each function may use 16 KiB of the stack. -/
def logLibrary (H : Heap (Data p)) (log c : Word) : Library where
  ready s := AbiEntry p 16384 s ∧ ∃ f : LogCall, s.pc = f.base ∧ LogSite p H log c f s.regs s.mem
  reply s t := Back s t ∧ ∀ f : LogCall, s.pc = f.base → f.Effect H log s t

/-- The addresses are different. -/
private theorem base_injective : Function.Injective LogCall.base := by
  intro f g same
  cases f <;> cases g <;> first | rfl | exact absurd same (by decide)

/-- Every admitted call has a reply. -/
theorem logLibrary_live (H : Heap (Data p)) (s : State) (h : (logLibrary H log c).ready s) :
    ∃ t, (logLibrary H log c).reply s t := by
  obtain ⟨_, f, at_, site⟩ := h
  have back (heap : Memory) :
      Back s ⟨s.regs 1, fun j => if j = 10 then log else s.regs j, heap⟩ :=
    ⟨rfl, rfl, fun j mem => ite_eq_right (by rintro rfl; revert mem; decide)⟩
  have only (g : LogCall) (same : s.pc = g.base) : g = f :=
    base_injective (same.symm.trans at_)
  by_cases builds : f.builds = true
  · obtain ⟨heap, step, string⟩ := empty_string (site.place builds).2.1
    refine ⟨_, back heap, fun g same => ?_⟩
    rw [only g same, LogCall.Effect, ite_eq_left builds]
    exact ⟨(step.parts (by simpa using .inl .refl)).less (by decide), 0, [], by decide, string,
      by simp⟩
  · refine ⟨_, back s.mem, fun g same => ?_⟩
    rw [only g same, LogCall.Effect, ite_eq_right builds]
    exact ⟨Since.refl.less (Nat.zero_le _), fun _ => rfl⟩

/-- A call of one of the functions. -/
private theorem call (f : LogCall) (cover : lib.Covers (logLibrary H log c))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (site : LogSite p H log c f r m) :
    Leads p lib ⟨f.base, r, m⟩ fun t =>
      Back ⟨f.base, r, m⟩ t ∧ f.Effect H log ⟨f.base, r, m⟩ t := by
  have entry : AbiEntry p 16384 ⟨f.base, r, m⟩ := by
    refine ⟨?_, link, stack.read, stack.write⟩
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
    omega
  obtain ⟨ready, live, allowed⟩ := cover ⟨f.base, r, m⟩ ⟨entry, f, rfl, site⟩
  exact .call ready live fun t reply => .done ⟨(allowed t reply).1, (allowed t reply).2 f rfl⟩

/-- A call of `LogInstance`. -/
theorem leads_log (cover : lib.Covers (logLibrary H log c)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (stackTaken : H.Owned m (r 2 - 16384#64) 16384) (room : ∃ k, H.room m (k + 4)) :
    Leads p lib ⟨LogCall.log.base, r, m⟩
      (Handed H ⟨LogCall.log.base, r, m⟩ [(r 2 - 16384#64, 16384)] fun q heap =>
        Since H [] [(r 2 - 16384#64, 16384)] 4 m heap ∧ q 10 = log) := by
  refine (call .log cover link stack ⟨stackTaken, trivial, (absurd · (by decide)), room⟩).mono ?_
  rintro t ⟨back, step, answer⟩
  exact ⟨back, step.keeps, step, answer rfl⟩

/-- A call that returns an answer or writes a message. -/
theorem leads_tell (f : LogCall) (quiet : f.builds = false)
    (cover : lib.Covers (logLibrary H log c)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (stackTaken : H.Owned m (r 2 - 16384#64) 16384) (room : ∃ k, H.room m (k + 4))
    (arguments : f.Arguments p H log c r m) :
    Leads p lib ⟨f.base, r, m⟩
      (Handed H ⟨f.base, r, m⟩ [(r 2 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 2 - 16384#64, 16384)] 4 m heap) := by
  refine (call f cover link stack ⟨stackTaken, arguments, (absurd · (by simp [quiet])),
    room⟩).mono ?_
  rintro t ⟨back, effect⟩
  rw [LogCall.Effect, ite_eq_right (by simp [quiet])] at effect
  exact ⟨back, effect.1.keeps, effect.1⟩

/-- A call that builds a string. -/
theorem leads_print (f : LogCall) (builds : f.builds = true)
    (cover : lib.Covers (logLibrary H log c)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (stackTaken : H.Owned m (r 2 - 16384#64) 16384) (room : ∃ k, H.room m (k + 4))
    (arguments : f.Arguments p H log c r m) (own : Owned p.readable p.writable 8 (r 10, 32))
    (taken : H.Owned m (r 10) 32) (gap : Apart (r 2 - 16384#64, 16384) (r 10, 32)) :
    Leads p lib ⟨f.base, r, m⟩
      (Handed H ⟨f.base, r, m⟩ [(r 10, 32), (r 2 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 10, 32), (r 2 - 16384#64, 16384)] 4 m heap ∧
          ∃ n bs, n + 1 ≤ 2 ^ 20 ∧ StringAt p H (r 10) n bs heap ∧ ∀ q ∈ bs, Unused H m q) := by
  refine (call f cover link stack ⟨stackTaken, arguments, fun _ => ⟨own, taken, gap⟩,
    room⟩).mono ?_
  rintro t ⟨back, effect⟩
  rw [LogCall.Effect, ite_eq_left builds] at effect
  exact ⟨back, effect.1.keeps, effect⟩

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
