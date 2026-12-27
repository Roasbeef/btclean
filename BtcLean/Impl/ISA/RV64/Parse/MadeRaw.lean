import BtcLean.Impl.ISA.RV64.Parse.RawAt
import BtcLean.Impl.ISA.RV64.Parse.TxDraft

/-!
  # The parts of a transaction as one object on RV64

  The reader keeps the two vectors, the version and the lock time next to each
  other in its frame.

  Checked claims:
  * `made_raw`: together they represent a transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {H : Heap (Data p)} {far : Word → Prop} {a : Word} {m : Memory}
  {α β : Type} {row : Word → α → Memory → Prop} {row' : Word → β → Memory → Prop} {f : α → β}
  {step : Nat} {xs : List α}

/-- Records that also represent other values, at a fixed distance. -/
theorem rows_map (d : Word) (each : ∀ a x, row a x m → row' (a + d) (f x) m)
    (h : Rows p row step a xs m) : Rows p row' step (a + d) (xs.map f) m := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨each _ _ h.1, ?_⟩
    have := ih h.2
    rwa [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 step), ← BitVec.add_assoc] at this

/-- Vectors of records that also represent other values. -/
theorem vector_map (each : ∀ a x, row a x m → row' a (f x) m) (h : VectorAt p row step a xs m) :
    VectorAt p row' step a (xs.map f) m := by
  obtain ⟨header, b, first, last, room, rows⟩ := h
  have count : (xs.map f).length = xs.length := List.length_map _
  refine ⟨header, b, first, by rw [count]; exact last, by rw [count]; exact room, ?_⟩
  have := rows_map (row' := row') (f := f) 0#64
    (fun a x own => by rw [BitVec.add_zero]; exact each a x own) rows
  rwa [BitVec.add_zero] at this

/-- The two vectors, the version and the lock time represent a transaction. -/
theorem made_raw {tx : Tx} {ver time : UInt32} {ins : List SegwitInput} {outs : List TxOut}
    (one : Made H (vectorLayout fullLayout) far a ins m)
    (two : Made H (vectorLayout outputLayout) far (a + 24#64) outs m)
    (version : readLE m (a + 48#64) 4 = ver.toBitVec.setWidth 64)
    (lockTime : readLE m (a + 52#64) 4 = time.toBitVec.setWidth 64)
    (fits : TxFits tx ver ins outs time) : Made H rawLayout far a tx m := by
  obtain ⟨_, parts, fresh, all⟩ := one
  obtain ⟨_, parts', fresh', all'⟩ := two
  refine ⟨trivial, fun y => parts y ∨ parts' y, fun y own => own.elim (fresh y) (fresh' y),
    fun b out shown moved keep => ?_⟩
  have head : Shown p.readable 8 (b, 24) :=
    ⟨shown.aligned, Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 56) _) shown.read.1,
      fun i lt => shown.read.2 i (Nat.lt_trans lt (by decide : 24 < 56))⟩
  have tail : Shown p.readable 8 (b + 24#64, 24) := ⟨by
    have := shown.aligned
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
    omega, (shown_slice (o := 24) shown (by decide)).read⟩
  have first := all b out head (fun i lt own => moved i (Nat.lt_trans lt (by decide)) (.inl own))
    fun y own => keep y (.inl own)
  have second := all' (b + 24#64) out tail (fun i lt own => by
    have := moved (24 + i) (by change i < 24 at lt; change 24 + i < 56; omega)
      (.inr (.inl ⟨by omega, by change i < 16 at own; omega⟩))
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this)
    fun y own => keep y (.inr own)
  have part : Part (b + 24#64, 24) (b, 56) := part_slice (o := 24) (by decide)
  have first := (vectorLayout fullLayout).mono (shut_tighter (more := fun y =>
    (parts y ∨ parts' y) ∨ Hits (b, 56) y) fun y own => by
      rcases own with own | hit
      · exact .inl (.inl own)
      · exact .inr (Nat.lt_trans hit (by decide : 24 < 56))) first
  have second := (vectorLayout outputLayout).mono (shut_tighter (more := fun y =>
    (parts y ∨ parts' y) ∨ Hits (b, 56) y) fun y own => by
      rcases own with own | hit
      · exact .inl (.inr own)
      · exact .inr (part y hit)) second
  refine ⟨shut_given shown fun y hit => .inr hit, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fits.inputs]
    exact vector_map (fun a x own => own.1) first
  · obtain ⟨_, c, start, _, _, rows⟩ := first
    rw [fits.witness, start]
    exact rows_map 80#64 (fun a x own => vector_map (fun a x own => own) own.2) rows
  · rw [fits.outputs]
    exact second
  · rw [fits.version, ← version]
    exact moved.field 48 4 (by decide) fun i low high => .inr (.inr low)
  · rw [fits.lockTime, ← lockTime]
    exact moved.field 52 4 (by decide) fun i low high => .inr (.inr (by omega))

end BtcLean.Impl.ISA.RV64.Parse
