import BtcLean.Impl.ISA.RV64.Chain.Go.BlockAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep

/-!
  # Transactions stay transactions

  Checked claims:

  * `Extends.slice`, `Extends.rows`, `Extends.item`: slices and arrays are also
    slices and arrays for more inputs.
  * `Extends.input`, `Extends.output`, `Extends.tx`: so are inputs, outputs and transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules

variable {G : Program} {S S' : Given} {a : Word} {n stride : Nat} {α : Type}
  {P P' : Word → α → Prop} {xs : List α} {bytes : List UInt8}

/-- A slice header. -/
theorem Extends.slice (e : Extends S S') (own : Within S.I (a, 24)) (h : Slice S a n) :
    Slice S' a n ∧ S'.data a = S.data a := by
  have front : Part (a, 8) (a, 24) := by region
  have middle : Part (a + 8#64, 8) (a, 24) := by region
  have back : Part (a + 16#64, 8) (a, 24) := by region
  obtain ⟨len, small, c, cap, le, few⟩ := h
  exact ⟨⟨(e.read (own.part middle)).trans len, small, c, (e.read (own.part back)).trans cap, le,
    few⟩, e.read (own.part front)⟩

/-- An array. -/
theorem Extends.rows (e : Extends S S')
    (step : ∀ a x, x ∈ xs → Within S.I (a, stride) → P a x → P' a x) (h : Rows G S stride P a xs) :
    Rows G S' stride P' a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨shown, own, at_, rest⟩ := h
    exact ⟨shown, e.within own, step a x (.head _) own at_,
      ih (fun a y mem => step a y (.tail _ mem)) rest⟩

/-- An array of pointers. -/
theorem Extends.pointers (e : Extends S S') (step : ∀ a x, x ∈ xs → P a x → P' a x)
    (h : Pointers G S P a xs) : Pointers G S' P' a xs :=
  e.rows (fun a x mem own at_ => by
    have same : S'.data a = S.data a := e.read own
    rw [same]
    exact step _ x mem at_) h

/-- A byte string with its slice header. -/
theorem Extends.item (e : Extends S S') (own : Within S.I (a, 24)) (h : ItemAt G S a bytes) :
    ItemAt G S' a bytes := by
  obtain ⟨slice, same⟩ := e.slice own h.1
  refine ⟨slice, ?_⟩
  rw [same]
  exact e.text h.2

/-- An input with its witness. -/
theorem Extends.input {i : SegwitInput} (e : Extends S S') (h : InputAt G S a i) :
    InputAt G S' a i := by
  have own := h.own
  have script : Part (a + 40#64, 24) (a, 96) := by region
  have witness : Part (a + 64#64, 24) (a, 96) := by region
  have index : Part (a + 32#64, 4) (a, 96) := by region
  have sequence : Part (a + 88#64, 4) (a, 96) := by region
  obtain ⟨slice, same⟩ := e.slice (own.part witness) h.witness
  refine ⟨h.shown, e.within own, e.text h.hash, (e.read (own.part index)).trans h.index,
    e.item (own.part script) h.script, slice, ?_, (e.read (own.part sequence)).trans h.sequence⟩
  rw [same]
  exact e.rows (fun a x _ own at_ => e.item own at_) h.items

/-- An output. -/
theorem Extends.output {o : TxOut} (e : Extends S S') (h : OutputAt G S a o) :
    OutputAt G S' a o := by
  have own := h.own
  have script : Part (a + 8#64, 24) (a, 32) := by region
  have value : Part (a, 8) (a, 32) := by region
  exact ⟨h.shown, e.within own, (e.read (own.part value)).trans h.value,
    e.item (own.part script) h.script⟩

/-- A transaction. -/
theorem Extends.tx {tx : Tx} (e : Extends S S') (h : TxAt G S a tx) : TxAt G S' a tx := by
  have own := h.own
  have version : Part (a, 4) (a, 64) := by region
  have ins : Part (a + 8#64, 24) (a, 64) := by region
  have outs : Part (a + 32#64, 24) (a, 64) := by region
  have lock : Part (a + 56#64, 4) (a, 64) := by region
  obtain ⟨one, same⟩ := e.slice (own.part ins) h.ins
  obtain ⟨two, same'⟩ := e.slice (own.part outs) h.outs
  refine ⟨h.shown, e.within own, (e.read (own.part version)).trans h.version, one, ?_, two, ?_,
    (e.read (own.part lock)).trans h.lockTime⟩
  · rw [same]
    exact e.pointers (fun _ _ _ => e.input) h.inputs
  · rw [same']
    exact e.pointers (fun _ _ _ => e.output) h.outputs

end BtcLean.Impl.ISA.RV64.Go
