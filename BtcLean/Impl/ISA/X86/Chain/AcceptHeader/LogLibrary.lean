import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.LogSite
import BtcLean.Impl.ISA.X86.Chain.FormatLibrary

/-!
  # The contract of the log in Core on x86-64

  The functions of the log use locks, files and the streams of the C++ library, so they stay
  outside the proof. The contract allows any answer to a question. It promises a string when
  the function builds one, and says nothing about its text.

  The functions may request blocks and return them. They change their stack and memory that
  the caller does not use, such as the state of the log.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_log`, `leads_tell`, `leads_print`: the calls.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (StringAt Since Unused empty_string)
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (LogCall)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {log c fs : Word}
  {m : Memory} {r : Nat → Word} {g : Flags}

/-- What the function `f` may do. -/
def Effect (H : Heap (UserData p)) (log : Word) (s t : State) (f : LogCall) : Prop :=
  if f.builds then
    Since H [] [(s.regs 7, 32), (s.regs 4 - 16384#64, 16384)] 4 s.mem t.mem ∧
      ∃ n bs, n + 1 ≤ 2 ^ 20 ∧ StringAt (user p) H (s.regs 7) n bs t.mem ∧
        ∀ q ∈ bs, Unused H s.mem q
  else Since H [] [(s.regs 4 - 16384#64, 16384)] 4 s.mem t.mem ∧ (f = .log → t.regs 0 = log)

/-- The contract. Each function may use 16 KiB of the stack. -/
def logLibrary (H : Heap (UserData p)) (log c : Word) : Library where
  ready s := SysVEntry p 16384 s ∧ ∃ f : LogCall, s.pc = base f ∧ LogSite p H log c f s.regs s.mem
  reply s t := CoreSha.Back s t ∧ ∀ f : LogCall, s.pc = base f → Effect H log s t f

/-- The addresses are different. -/
private theorem base_injective : Function.Injective base := by
  intro f g same
  cases f <;> cases g <;> first | rfl | exact absurd same (by decide)

/-- Every admitted call has a reply. -/
theorem logLibrary_live (H : Heap (UserData p)) (s : State) (h : (logLibrary H log c).ready s) :
    ∃ t, (logLibrary H log c).reply s t := by
  obtain ⟨_, f, at_, site⟩ := h
  have only (g : LogCall) (same : s.pc = base g) : g = f :=
    base_injective (same.symm.trans at_)
  by_cases builds : f.builds = true
  · obtain ⟨heap, step, string⟩ := empty_string (site.place builds).2.1
    refine ⟨answer s log heap, answer_back .., fun g same => ?_⟩
    rw [only g same, Effect, ite_eq_left builds]
    exact ⟨(step.parts (by simpa using .inl .refl)).less (by decide), 0, [], by decide, string,
      by simp⟩
  · refine ⟨answer s log s.mem, answer_back .., fun g same => ?_⟩
    rw [only g same, Effect, ite_eq_right builds]
    exact ⟨Since.refl.less (Nat.zero_le _), fun _ => rfl⟩

section
variable (cover : lib.Covers (logLibrary H log c)) (link : Canonical (readLE m (r 4) 8))
  (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 16392#64, 16392))
  (top : Shown (reads p) 8 (r 4, 8))

include cover link df stack top

/-- A call of one of the functions. -/
private theorem call (f : LogCall) (site : LogSite p H log c f r m) :
    Leads p lib ⟨base f, r, g, m, fs⟩ fun t =>
      CoreSha.Back ⟨base f, r, g, m, fs⟩ t ∧ Effect H log ⟨base f, r, g, m, fs⟩ t f := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨base f, r, g, m, fs⟩
    ⟨wide_entry link df stack top _, f, rfl, site⟩
  exact .call ready live fun t reply => .done ⟨(allowed t reply).1, (allowed t reply).2 f rfl⟩

/-- A call of `LogInstance`. -/
theorem leads_log (stackTaken : H.Owned m (r 4 - 16384#64) 16384)
    (room : ∃ k, H.room m (k + 4)) :
    Leads p lib ⟨base .log, r, g, m, fs⟩
      (Handed H ⟨base .log, r, g, m, fs⟩ [(r 4 - 16384#64, 16384)] fun q heap =>
        Since H [] [(r 4 - 16384#64, 16384)] 4 m heap ∧ q 0 = log) := by
  refine (call cover link df stack top .log
    ⟨stackTaken, trivial, (absurd · (by decide)), room⟩).mono ?_
  rintro t ⟨back, step, answer⟩
  exact ⟨back, step.keeps, step, answer rfl⟩

/-- A call that returns an answer or writes a message. -/
theorem leads_tell (f : LogCall) (quiet : f.builds = false)
    (stackTaken : H.Owned m (r 4 - 16384#64) 16384) (room : ∃ k, H.room m (k + 4))
    (arguments : Arguments p H log c r m f) :
    Leads p lib ⟨base f, r, g, m, fs⟩
      (Handed H ⟨base f, r, g, m, fs⟩ [(r 4 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 4 - 16384#64, 16384)] 4 m heap) := by
  refine (call cover link df stack top f
    ⟨stackTaken, arguments, (absurd · (by simp [quiet])), room⟩).mono ?_
  rintro t ⟨back, effect⟩
  rw [Effect, ite_eq_right (by simp [quiet])] at effect
  exact ⟨back, effect.1.keeps, effect.1⟩

/-- A call that builds a string. -/
theorem leads_print (f : LogCall) (builds : f.builds = true)
    (stackTaken : H.Owned m (r 4 - 16384#64) 16384) (room : ∃ k, H.room m (k + 4))
    (arguments : Arguments p H log c r m f) (own : Owned (reads p) (writes p) 8 (r 7, 32))
    (taken : H.Owned m (r 7) 32) (gap : Apart (r 4 - 16384#64, 16384) (r 7, 32)) :
    Leads p lib ⟨base f, r, g, m, fs⟩
      (Handed H ⟨base f, r, g, m, fs⟩ [(r 7, 32), (r 4 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 7, 32), (r 4 - 16384#64, 16384)] 4 m heap ∧
          ∃ n bs, n + 1 ≤ 2 ^ 20 ∧ StringAt (user p) H (r 7) n bs heap ∧
            ∀ q ∈ bs, Unused H m q) := by
  refine (call cover link df stack top f
    ⟨stackTaken, arguments, fun _ => ⟨own, taken, gap⟩, room⟩).mono ?_
  rintro t ⟨back, effect⟩
  rw [Effect, ite_eq_left builds] at effect
  exact ⟨back, effect.1.keeps, effect⟩

end

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
