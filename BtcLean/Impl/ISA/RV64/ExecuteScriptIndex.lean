import BtcLean.Impl.Btcd.RiscV.Heap

/-!
  # The script index of the opcode loop on RV64

  The engine starts with two scripts. A P2SH spend appends the redeem script
  when the index becomes two, so the index determines the number of scripts.

  Checked claims:
  * Every index of the loop is below the number of scripts.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The number of scripts while the engine runs the script at the index. -/
def scriptCount (index : Word) : Word := if index = 2 then 3 else 2

/-- The unlocking script, the locking script or the redeem script. -/
def ScriptIndex (index : Word) : Prop := index = 0 ∨ index = 1 ∨ index = 2

variable {index : Word}

/-- The unlocking script. -/
theorem ScriptIndex.inl (h : index = 0) : ScriptIndex index := Or.inl h

/-- The locking script. -/
theorem ScriptIndex.inr (h : index = 1) : ScriptIndex index := Or.inr (Or.inl h)

/-- The redeem script. -/
theorem ScriptIndex.redeem : ScriptIndex 2 := Or.inr (Or.inr rfl)

/-- One of the constructor's two scripts. -/
theorem ScriptIndex.first (h : index = 0 ∨ index = 1) : ScriptIndex index :=
  h.elim ScriptIndex.inl ScriptIndex.inr

/-- A choice between the first two scripts is a script index. -/
instance : CoeOut (index = 0 ∨ index = 1) (ScriptIndex index) := ⟨ScriptIndex.first⟩

/-- The two scripts of the constructor. -/
theorem scriptCount_first (h : index = 0 ∨ index = 1) : scriptCount index = 2 := by
  rcases h with rfl | rfl <;> decide

/-- The index is below the number of scripts, also as a signed number. -/
theorem ScriptIndex.below (h : ScriptIndex index) :
    index.toNat < (scriptCount index).toNat ∧ index.toInt < (scriptCount index).toInt := by
  rcases h with rfl | rfl | rfl <;> decide

end BtcLean.Impl.ISA.RV64.Execute
