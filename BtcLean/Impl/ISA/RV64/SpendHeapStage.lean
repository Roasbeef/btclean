import BtcLean.Impl.ISA.RV64.EngineStackCall
import BtcLean.Impl.ISA.RV64.EngineStacks
import BtcLean.Impl.ISA.RV64.GoRuntimeExists
import BtcLean.Impl.ISA.RV64.Responds

/-!
  # The record `Stage`

  The arena still holds everything in `K`, and some room is left.

  Checked claims:
  * The responder is the library.
  * The records lie below the writable memory.
  * Checked code keeps the stage.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime

variable {K : Word → Prop} {room n cap : Nat} {m : Memory} {s t start stop : State}
  {sp g link typ ptr : Word} {desc : Array (BitVec 8)}

open Classical in
/-- The one reply of the library. There is none without enough room. -/
noncomputable def respond (s : State) : Option State :=
  if Fits arena s then some (plan arena s).2 else none

private theorem respond_iff : respond s = some t ↔ (library arena).reply s t := by
  unfold respond
  change _ ↔ t = _ ∧ _
  split
  · next yes => exact ⟨fun h => ⟨(Option.some.inj h).symm, yes⟩, fun h => congrArg some h.1.symm⟩
  · next no => exact ⟨fun h => absurd h (by simp), fun h => absurd h.2 no⟩

/-- The responder is the library. -/
theorem responds : Responds respond = library arena := by
  have reply : (Responds respond).reply = (library arena).reply := by
    funext s t
    exact propext respond_iff
  have ready : (Responds respond).ready = (library arena).ready := by
    funext s
    refine propext ⟨fun ⟨t, h⟩ => (respond_iff.mp h).2, fun h => ⟨_, respond_iff.mpr ⟨rfl, h⟩⟩⟩
  calc Responds respond = ⟨(Responds respond).ready, (Responds respond).reply⟩ := rfl
    _ = library arena := by rw [reply, ready]

/-- The arena still holds everything in `K`, and some room is left. -/
structure Stage (K : Word → Prop) (room : Nat) (m : Memory) : Prop where
  /-- The bytes are in use. -/
  live : ∀ x, K x → arena.strict.live m x
  /-- They are not records of the runtime. -/
  user : ∀ x, K x → ¬arena.strict.records x
  /-- There is room. -/
  room : room ≤ arena.strict.room m

/-- The records lie below the writable memory. -/
theorem fixed {x : Word} (mine : arena.strict.records x) : ¬access.writable x := by
  change arena.Record x at mine
  change ¬0x10000100 ≤ x.toNat
  have order := arena.order
  have cell : arena.table.toNat + 32 ≤ 0x10000100 := by decide
  unfold GoBump.Record at mine
  omega

/-- Checked code keeps the stage. -/
theorem Stage.run (h : Stage K room s.mem) (path : CheckedTrace access s t) :
    Stage K room t.mem := by
  obtain ⟨live, left⟩ := arena.strict.view s.mem t.mem fun x mine => path.frame (fixed mine)
  exact ⟨fun x k => live ▸ h.live x k, h.user, left ▸ h.room⟩

/-- Less room can be claimed. -/
theorem Stage.less {more : Nat} (h : Stage K room m) (le : more ≤ room) : Stage K more m :=
  ⟨h.live, h.user, le.trans h.room⟩

/-- Fewer bytes can be held. -/
theorem Stage.sub {J : Word → Prop} (h : Stage K room m) (le : ∀ x, J x → K x) :
    Stage J room m :=
  ⟨fun x j => h.live x (le x j), fun x j => h.user x (le x j), h.room⟩

/-- A range that lies in the arena. -/
def Within (ptr : Word) (n : Nat) : Prop :=
  0x10000100 ≤ ptr.toNat ∧ ptr.toNat + n ≤ 0x10800100

end BtcLean.Impl.ISA.RV64.Example
