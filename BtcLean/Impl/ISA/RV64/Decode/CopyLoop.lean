import BtcLean.Impl.ISA.RV64.Decode.CopyInput
import BtcLean.Impl.ISA.RV64.Decode.CopyPlan

/-!
  # The state of the copy loops

  Checked claims:

  * `CopyLoop.step`: one more script was copied.
  * `CopyLoop.next`: the next script is still staged.
  * `CopyLoop.keep`: parts of the transaction that are not slices do not change.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The scripts `done` were copied and the scripts `todo` were not. -/
structure CopyLoop (G : Program) (S : Given) (r : Nat → Word) (A : Activation) (f : Word)
    (k : Nat) (Z : Word) (T : Nat) (W : List (Word × Nat)) (M : Memory)
    (done todo : List (Word × List UInt8)) (heap : Memory) (s : Arena) (bs : List UInt8) :
    Prop where
  /-- The plan. -/
  plan : CopyPlan G W s.kept M Z T (done ++ todo)
  /-- The function runs. -/
  state : CopyAt G S r A f k ((Z, T) :: W) heap s bs
  /-- The scripts. -/
  copied : Copied W s.kept Z done todo M heap
  /-- The transaction itself is as before. -/
  msg : Same (r 10, 64) M heap
  /-- The variables. -/
  slots : CopySlots r Z T heap

variable {G : Program} {S : Given} {r : Nat → Word} {A : Activation} {f Z : Word} {k T : Nat}
  {W : List (Word × Nat)} {M m heap : Memory} {done todo : List (Word × List UInt8)}
  {c : Word × List UInt8} {s : Arena} {bs : List UInt8} {q : Word × Nat}

/-- One more script was copied. -/
theorem CopyLoop.step (h : CopyLoop G S r A f k Z T W M done (c :: todo) m s bs)
    (state : CopyAt G S r A f k ((Z, T) :: W) heap s bs)
    (step : CopyStep W s.kept Z (cellBytes done) c m heap) (msg : Same (r 10, 64) m heap)
    (slots : CopySlots r Z T heap) :
    CopyLoop G S r A f k Z T W M (done ++ [c]) todo heap s bs where
  plan := by
    rw [List.append_assoc]
    exact h.plan
  state := state
  copied := h.copied.step step h.plan.apart fun _ mem => h.plan.inside mem
  msg x hit := (msg x hit).trans (h.msg x hit)
  slots := slots

/-- The next script is still staged. -/
theorem CopyLoop.next (h : CopyLoop G S r A f k Z T W M done (c :: todo) heap s bs) :
    ∃ p, Staged G W s.kept heap c p := by
  obtain ⟨p, staged⟩ := h.plan.staged c (by simp)
  exact ⟨p, staged.same (h.copied.left c (.head _)) h.copied.kept⟩

/-- Parts of the transaction that are not slices do not change. -/
theorem CopyLoop.keep (h : CopyLoop G S r A f k Z T W M done todo heap s bs)
    (inside : Inside [q] W) (far : ∀ c ∈ done ++ todo, Apart q (c.1, 24)) : Same q M heap :=
  h.copied.other.same inside fun x hit => by
    rintro ⟨c, mem, bad⟩
    exact far c mem x hit bad

end BtcLean.Impl.ISA.RV64.Decode
