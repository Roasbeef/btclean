import BtcLean.Impl.ISA.Core.ShaPieces
import BtcLean.Impl.ISA.RV64.Chain.FormatLibrary
import BtcLean.Impl.ISA.RV64.Chain.Invalid.NoteCall

/-!
  # The contract of the calls in `InvalidChainFound` of Core on RV64

  Each call may use 16 KiB of the stack. `GetHex` and `FormatISO8601DateTime` write a string
  into the place of the caller, and its text can be in a new block of the heap.
  `CheckForkWarningConditions` may also change the ranges `W`.

  Checked claims:
  * `noteLibrary_live`: every admitted call has a reply.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry Data)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {state : Word} {m : Memory}
  {r : Nat → Word} {W : List (Word × Nat)}

/-- What the function `f` may do. -/
def NoteCall.Effect (H : Heap (Data p)) (W : List (Word × Nat)) (s t : State) : NoteCall → Prop
  | .hex | .time =>
    Since H [] [(s.regs 10, 32), (s.regs 2 - 16384#64, 16384)] 4 s.mem t.mem ∧
      ∃ n bs, n + 1 ≤ 2 ^ 20 ∧ StringAt p H (s.regs 10) n bs t.mem ∧ ∀ q ∈ bs, Unused H s.mem q
  | .double | .log | .print => Since H [] [(s.regs 2 - 16384#64, 16384)] 4 s.mem t.mem
  | .warn => Since H [] ((s.regs 2 - 16384#64, 16384) :: W) 4 s.mem t.mem

/-- The contract. -/
def noteLibrary (H : Heap (Data p)) (state : Word) (W : List (Word × Nat)) : Library where
  ready s := AbiEntry p 16384 s ∧ ∃ f : NoteCall, s.pc = f.base ∧
    H.Owned s.mem (s.regs 2 - 16384#64) 16384 ∧ f.Arguments p H state s.regs s.mem ∧
      (f.builds = true → Owned p.readable p.writable 8 (s.regs 10, 32) ∧
        H.Owned s.mem (s.regs 10) 32 ∧ Apart (s.regs 2 - 16384#64, 16384) (s.regs 10, 32)) ∧
        ∃ k, H.room s.mem (k + 4)
  reply s t := Back s t ∧ ∀ f : NoteCall, s.pc = f.base → f.Effect H W s t

/-- Every admitted call has a reply. -/
theorem noteLibrary_live (H : Heap (Data p)) (s : State) (h : (noteLibrary H state W).ready s) :
    ∃ t, (noteLibrary H state W).reply s t := by
  obtain ⟨_, f, at_, _, _, place, _⟩ := h
  have only (g : NoteCall) (same : s.pc = g.base) : g = f := by
    have : g.base = f.base := same.symm.trans at_
    revert this
    cases f <;> cases g <;> first | exact fun _ => rfl | exact fun is => absurd is (by decide)
  have back (heap : Memory) : Back s ⟨s.regs 1, s.regs, heap⟩ := ⟨rfl, rfl, fun _ _ => rfl⟩
  have builds (yes : f.builds = true) : ∃ heap,
      Since H [] [(s.regs 10, 32), (s.regs 2 - 16384#64, 16384)] 4 s.mem heap ∧
        ∃ n bs, n + 1 ≤ 2 ^ 20 ∧ StringAt p H (s.regs 10) n bs heap ∧
          ∀ q ∈ bs, Unused H s.mem q := by
    obtain ⟨heap, step, string⟩ := empty_string (place yes).2.1
    exact ⟨heap, (step.parts (by simpa using .inl .refl)).less (by decide), 0, [], by decide,
      string, by simp⟩
  have quiet (S : List (Word × Nat)) : Since H [] S 4 s.mem s.mem :=
    Since.refl.less (Nat.zero_le _)
  cases f with
  | hex =>
    obtain ⟨heap, effect⟩ := builds rfl
    exact ⟨_, back heap, fun g same => by rw [only g same]; exact effect⟩
  | time =>
    obtain ⟨heap, effect⟩ := builds rfl
    exact ⟨_, back heap, fun g same => by rw [only g same]; exact effect⟩
  | double => exact ⟨_, back s.mem, fun g same => by rw [only g same]; exact quiet _⟩
  | log => exact ⟨_, back s.mem, fun g same => by rw [only g same]; exact quiet _⟩
  | print => exact ⟨_, back s.mem, fun g same => by rw [only g same]; exact quiet _⟩
  | warn => exact ⟨_, back s.mem, fun g same => by rw [only g same]; exact quiet _⟩

/-- A call of one of the functions. -/
private theorem note (f : NoteCall) (cover : lib.Covers (noteLibrary H state W))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (taken : H.Owned m (r 2 - 16384#64) 16384) (arguments : f.Arguments p H state r m)
    (place : f.builds = true → Owned p.readable p.writable 8 (r 10, 32) ∧ H.Owned m (r 10) 32 ∧
      Apart (r 2 - 16384#64, 16384) (r 10, 32)) (room : ∃ k, H.room m (k + 4)) :
    Leads p lib ⟨f.base, r, m⟩ fun t =>
      Back ⟨f.base, r, m⟩ t ∧ f.Effect H W ⟨f.base, r, m⟩ t := by
  have entry : AbiEntry p 16384 ⟨f.base, r, m⟩ := by
    refine ⟨?_, link, stack.read, stack.write⟩
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
    omega
  obtain ⟨ready, live, allowed⟩ := cover ⟨f.base, r, m⟩
    ⟨entry, f, rfl, taken, arguments, place, room⟩
  exact .call ready live fun t reply => .done ⟨(allowed t reply).1, (allowed t reply).2 f rfl⟩

/-- A call that writes nothing but its stack. -/
theorem leads_noteQuiet (f : NoteCall) (quiet : f = .double ∨ f = .log ∨ f = .print)
    (cover : lib.Covers (noteLibrary H state W)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (taken : H.Owned m (r 2 - 16384#64) 16384) (arguments : f.Arguments p H state r m)
    (room : ∃ k, H.room m (k + 4)) :
    Leads p lib ⟨f.base, r, m⟩
      (Handed H ⟨f.base, r, m⟩ [(r 2 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 2 - 16384#64, 16384)] 4 m heap) := by
  have none : f.builds = false := by rcases quiet with rfl | rfl | rfl <;> rfl
  refine (note f cover link stack taken arguments (absurd · (by simp [none])) room).mono ?_
  rintro t ⟨back, effect⟩
  have step : Since H [] [(r 2 - 16384#64, 16384)] 4 m t.mem := by
    rcases quiet with rfl | rfl | rfl <;> exact effect
  exact ⟨back, step.keeps, step⟩

/-- A call that builds a string. -/
theorem leads_noteString (f : NoteCall) (builds : f = .hex ∨ f = .time)
    (cover : lib.Covers (noteLibrary H state W)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (taken : H.Owned m (r 2 - 16384#64) 16384) (arguments : f.Arguments p H state r m)
    (own : Owned p.readable p.writable 8 (r 10, 32)) (used : H.Owned m (r 10) 32)
    (gap : Apart (r 2 - 16384#64, 16384) (r 10, 32)) (room : ∃ k, H.room m (k + 4)) :
    Leads p lib ⟨f.base, r, m⟩
      (Handed H ⟨f.base, r, m⟩ [(r 10, 32), (r 2 - 16384#64, 16384)] fun _ heap =>
        Since H [] [(r 10, 32), (r 2 - 16384#64, 16384)] 4 m heap ∧
          ∃ n bs, n + 1 ≤ 2 ^ 20 ∧ StringAt p H (r 10) n bs heap ∧ ∀ q ∈ bs, Unused H m q) := by
  refine (note f cover link stack taken arguments (fun _ => ⟨own, used, gap⟩) room).mono ?_
  rintro t ⟨back, effect⟩
  have done : Since H [] [(r 10, 32), (r 2 - 16384#64, 16384)] 4 m t.mem ∧
      ∃ n bs, n + 1 ≤ 2 ^ 20 ∧ StringAt p H (r 10) n bs t.mem ∧ ∀ q ∈ bs, Unused H m q := by
    rcases builds with rfl | rfl <;> exact effect
  exact ⟨back, done.1.keeps, done⟩

/-- A call of `CheckForkWarningConditions`. -/
theorem leads_noteWarn (cover : lib.Covers (noteLibrary H state W))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (taken : H.Owned m (r 2 - 16384#64) 16384) (this_ : r 10 = state)
    (room : ∃ k, H.room m (k + 4)) :
    Leads p lib ⟨NoteCall.warn.base, r, m⟩
      (Handed H ⟨NoteCall.warn.base, r, m⟩ ((r 2 - 16384#64, 16384) :: W) fun _ heap =>
        Since H [] ((r 2 - 16384#64, 16384) :: W) 4 m heap) := by
  refine (note .warn cover link stack taken this_ (absurd · (by simp [NoteCall.builds]))
    room).mono ?_
  rintro t ⟨back, step⟩
  exact ⟨back, step.keeps, step⟩

end BtcLean.Impl.ISA.RV64.Chain
