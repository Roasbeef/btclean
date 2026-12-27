import BtcLean.Impl.ISA.BlockRules.CoinLoad
import BtcLean.Impl.ISA.BlockRules.CoinNeed

/-!
  # The coins that a block could overwrite in btcd

  For the rule of BIP30, btcd loads the coins with the outpoints of all outputs of a block. It
  rejects the block if one of these coins is not spent.

  Checked claims:
  * `createdBy_length`: there is one outpoint for each output.
  * `CoinTable.gone_load`: behind the loading, btcd finds a coin that is not spent exactly when
    the view has shown one before.
-/

namespace BtcLean.Impl.ISA.BlockRules

/-- The outpoints of the outputs of some transactions. -/
def createdBy (txs : List Tx) : List OutPoint :=
  txs.flatMap fun tx => tx.body.creates.map Prod.fst

/-- There is one outpoint for each output. -/
theorem createdBy_length (txs : List Tx) :
    (createdBy txs).length = (txs.map fun tx => tx.body.outputs.val.length).sum := by
  simp [createdBy, List.length_flatMap, TxBody.creates]

/-- The view has no coin for the outpoint that is not spent. -/
def CoinTable.gone (t : CoinTable) (o : OutPoint) : Prop := ∀ e, t.entry o = some e → e.spent

variable {t : CoinTable} {base : OutPoint → Option Coin} {o : OutPoint}

/-- With an entry in the view, the entry decides. -/
theorem CoinTable.gone_iff (some_ : (t o).isSome) : t.gone o ↔ t.shown base o = none := by
  obtain ⟨e, at_⟩ := Option.isSome_iff_exists.mp some_
  rw [shown_some at_]
  unfold gone entry coinOf
  rw [at_]
  cases e with
  | none => simp
  | some e => cases one : e.spent <;> simp [one]

/-- The entries `es` come from the coins `base` below the view. -/
theorem CoinTable.gone_load {os : List OutPoint} {es : List (Option CoinEntry)}
    (eq : (t.missing os).map base = es.map coinOf) (mem : o ∈ os) :
    (t.load ((t.missing os).zip es)).gone o ↔ t.shown base o = none := by
  have length : (t.missing os).length = es.length := by simpa using congrArg List.length eq
  have right : ∀ x ∈ (t.missing os).zip es, coinOf x.2 = base x.1 := fun x mem => by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
    have lt' : i < es.length := by simp at lt; omega
    have := congrArg (·[i]?) eq
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt', List.getElem?_eq_getElem
      (length ▸ lt' : i < (t.missing os).length), Option.map_some, Option.some.injEq] at this
    simpa using this.symm
  have new : ∀ x ∈ (t.missing os).zip es, t x.1 = none := fun x mem => by
    have := (List.mem_filter.mp (List.of_mem_zip (a := x.1) (b := x.2) mem).1).2
    simpa using this
  rw [← shown_load (t := t) right new]
  refine gone_iff ?_
  rcases load_mem (t := t) (l := (t.missing os).zip es) o with ⟨no, same⟩ | ⟨e, _, same⟩
  · rw [same]
    rw [List.map_fst_zip length.le] at no
    by_contra none
    exact no (List.mem_filter.mpr ⟨mem, by simpa using none⟩)
  · rw [same]
    rfl

end BtcLean.Impl.ISA.BlockRules
