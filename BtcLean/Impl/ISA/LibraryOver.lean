import BtcLean.Impl.ISA.Library
import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.ShaReply

/-!
  # A library with some calls of its own

  A model of the Go runtime answers a fixed set of calls. This module adds
  replies for more entry points in front of such a model, which stays as it is.

  Checked claims:
  * A call without a new reply keeps its contract.
  * A call with a new reply meets every contract that the reply satisfies.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {σ : Type} {own : σ → Option σ} {base : Library σ} {s t : σ} {result : σ → Prop}

/-- The library that answers a call with `own` if this gives a reply. All other
calls go to `base`. -/
def Library.over (own : σ → Option σ) (base : Library σ) : Library σ where
  ready s := own s = none → base.ready s
  reply s t := own s = some t ∨ own s = none ∧ base.reply s t

/-- A call without a new reply has the replies of the old library. -/
theorem Library.over_reply (pass : own s = none) :
    (Library.over own base).reply s t ↔ base.reply s t := by
  simp [Library.over, pass]

/-- A call without a new reply may be made if the old library is ready. -/
theorem Library.over_ready (pass : own s = none) :
    (Library.over own base).ready s ↔ base.ready s := by
  simp [Library.over, pass]

/-- A call without a new reply keeps its contract. -/
theorem Library.over_pass (pass : own s = none)
    (h : base.ready s ∧ (∃ t, base.reply s t) ∧ ∀ t, base.reply s t → result t) :
    (Library.over own base).ready s ∧ (∃ t, (Library.over own base).reply s t) ∧
      ∀ t, (Library.over own base).reply s t → result t := by
  simpa only [Library.over_ready pass, Library.over_reply pass] using h

/-- A call with a new reply meets each contract that the reply satisfies. -/
theorem Library.over_own (eq : own s = some t) (h : result t) :
    (Library.over own base).ready s ∧ (∃ t, (Library.over own base).reply s t) ∧
      ∀ t, (Library.over own base).reply s t → result t := by
  refine ⟨fun no => by simp [eq] at no, ⟨t, .inl eq⟩, fun u reply => ?_⟩
  rcases reply with one | ⟨no, -⟩
  · obtain rfl := Option.some.inj (eq.symm.trans one)
    exact h
  · simp [eq] at no

/-- Memory after a list of bytes was written at `a`. -/
def writeList (m : Memory) (a : Word) (bytes : List UInt8) : Memory := fun x =>
  if (x - a).toNat < bytes.length then (bytes.getD (x - a).toNat 0).toBitVec else m x

variable {m : Memory} {a : Word} {bytes : List UInt8}

/-- The written bytes can be read back. -/
theorem writeList_byte (small : bytes.length < 2 ^ 64) {i : Nat} (lt : i < bytes.length) :
    writeList m a bytes (a + word i) = (bytes.getD i 0).toBitVec := by
  have off : (a + word i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  rw [writeList, off, ite_eq_left lt]

/-- The written slice is the list. -/
theorem writeList_argument {n : Nat} (size : bytes.length = n) (small : n < 2 ^ 64) :
    ShaReply.argument (writeList m a bytes) a (word n) = bytes := by
  subst size
  refine ShaReply.reads rfl small fun j lt => ?_
  rw [writeList_byte small lt]
  simp [lt]

/-- Only the written range changes. -/
theorem writeList_changes : Changes [(a, bytes.length)] m (writeList m a bytes) := fun x off => by
  have := off _ (.head _)
  rw [writeList, ite_eq_right (by dsimp only at this; omega)]

end BtcLean.Impl.ISA
