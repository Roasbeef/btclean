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

/-- The library of the examples. It has at most one reply for a call. -/
noncomputable abbrev spendLibrary : Library := library (chosen access arena.strict) access arena

/-- The library for the hash functions meets their contracts. -/
theorem performs : Performs (chosen access arena.strict) access arena.strict :=
  chosen_performs usable

private theorem unique (one : spendLibrary.reply s t) (two : spendLibrary.reply s stop) :
    t = stop := by
  by_cases none : plan arena s = none
  · obtain ⟨-, h, rfl⟩ := one.1 none
    obtain ⟨-, k, rfl⟩ := two.1 none
    rfl
  obtain ⟨n, eq, -⟩ := one.2 none
  obtain ⟨k, same, -⟩ := two.2 none
  exact congrArg Prod.snd (Option.some.inj (eq.symm.trans same))

private theorem ready_iff : spendLibrary.ready s ↔ ∃ t, spendLibrary.reply s t := by
  constructor
  · rintro (⟨none, ask⟩ | ⟨some', n, t, eq, fits⟩)
    · obtain ⟨-, t, reply⟩ := performs.serves s ask
      exact ⟨t, fun _ => reply, fun some' => absurd none some'⟩
    · exact ⟨t, fun none => absurd none some', fun _ => ⟨n, eq, fits⟩⟩
  rintro ⟨t, reply⟩
  by_cases none : plan arena s = none
  · exact .inl ⟨none, (reply.1 none).1⟩
  · obtain ⟨n, eq, fits⟩ := reply.2 none
    exact .inr ⟨none, n, t, eq, fits⟩

open Classical in
/-- The one reply of the library. There is none without enough room. -/
noncomputable def respond (s : State) : Option State :=
  if h : ∃ t, spendLibrary.reply s t then some h.choose else none

/-- The responder gives the replies of the library. -/
theorem respond_iff : respond s = some t ↔ spendLibrary.reply s t := by
  unfold respond
  split
  · next yes => exact ⟨fun h => Option.some.inj h ▸ yes.choose_spec,
      fun h => congrArg some (unique yes.choose_spec h)⟩
  · next no => exact ⟨fun h => absurd h (by simp), fun h => absurd ⟨t, h⟩ no⟩

/-- The responder is the library. -/
theorem responds : Responds respond = spendLibrary := by
  have reply : (Responds respond).reply = spendLibrary.reply := by
    funext s t
    exact propext respond_iff
  have ready : (Responds respond).ready = spendLibrary.ready := by
    funext s
    exact propext ((exists_congr fun _ => respond_iff).trans ready_iff.symm)
  calc Responds respond = ⟨(Responds respond).ready, (Responds respond).reply⟩ := rfl
    _ = spendLibrary := by rw [reply, ready]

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
