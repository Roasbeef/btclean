import BtcLean.Impl.ISA.X86.Library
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

/-- Every reply permitted by the library leads to the conclusion, and
each call has at least one permitted reply. This is the least predicate
closed under stopping, checked code and answered calls. -/
def Served (p : Permissions) (lib : Library) (post : State → Prop) (s : State) : Prop :=
  ∀ Q : State → Prop, (∀ s, post s → Q s) → (∀ s t, CheckedTrace p s t → Q t → Q s) →
    (∀ s, lib.ready s → (∃ t, lib.reply s t) → (∀ t, lib.reply s t → Q t) → Q s) → Q s

variable {p : Permissions} {lib : Library} {post out : State → Prop} {s t : State}

/-- The run may stop once the conclusion holds. -/
theorem Served.done (h : post s) : Served p lib post s := fun _ stop _ _ => stop s h

/-- Checked instructions lead to the rest of the run. -/
theorem Served.code (path : CheckedTrace p s t) (h : Served p lib post t) :
    Served p lib post s := fun Q stop code call => code s t path (h Q stop code call)

/-- A call continues from every reply. -/
theorem Served.call (ready : lib.ready s) (some : ∃ t, lib.reply s t)
    (h : ∀ t, lib.reply s t → Served p lib post t) : Served p lib post s :=
  fun Q stop code call => call s ready some fun t reply => h t reply Q stop code call

/-- A run to an intermediate condition composes with a run from it. -/
theorem Served.bind (h : Served p lib post s) (k : ∀ t, post t → Served p lib out t) :
    Served p lib out s :=
  h (Served p lib out) k (fun _ _ path => .code path) fun _ ready some => .call ready some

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
