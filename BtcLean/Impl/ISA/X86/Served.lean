import BtcLean.Impl.ISA.X86.CheckedBlock

/-!
  # Runs that call modeled library services

  The checked code calls functions whose own machine code is outside
  the proof. A library states what the caller must establish at an
  entry and which states it may return. A run alternates checked code
  with calls. After a call it must succeed for every admitted reply.

  Checked claims:
  * A run extends to the left along any checked path.
  * A weaker conclusion holds of the same run.
  * Consecutive runs compose.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The contract for calls that leave the checked code. -/
structure Library where
  /-- What the caller must establish at the entry. -/
  ready : State → Prop
  /-- The states that the service may return from that entry. -/
  reply : State → State → Prop

/-- Every reply permitted by the library leads to the conclusion, and
each call has at least one permitted reply. -/
inductive Served (p : Permissions) (lib : Library) (post : State → Prop) : State → Prop
  /-- The run may stop once the conclusion holds. -/
  | done {s : State} : post s → Served p lib post s
  /-- Checked instructions lead to the rest of the run. -/
  | code {s t : State} : CheckedTrace p s t → Served p lib post t → Served p lib post s
  /-- A call continues from every reply. -/
  | call {s : State} : lib.ready s → (∃ t, lib.reply s t) →
      (∀ t, lib.reply s t → Served p lib post t) → Served p lib post s

variable {p : Permissions} {lib : Library} {post out : State → Prop} {s : State}

/-- A run to an intermediate condition composes with a run from it. -/
theorem Served.bind (h : Served p lib post s) (k : ∀ t, post t → Served p lib out t) :
    Served p lib out s := by
  induction h with
  | done hp => exact k _ hp
  | code path _ ih => exact .code path ih
  | call ready reply _ ih => exact .call ready reply ih

/-- A run establishes every consequence of its conclusion. -/
theorem Served.mono (h : Served p lib post s) (k : ∀ t, post t → out t) :
    Served p lib out s :=
  h.bind fun t hp => .done (k t hp)

/-- A checked block leads to the rest of the run. -/
theorem Served.block (h : CheckedArrives p s post) (k : ∀ t, post t → Served p lib out t) :
    Served p lib out s := by
  obtain ⟨_, t, path, hp⟩ := h
  exact .code path (k t hp)

end BtcLean.Impl.ISA.X86
