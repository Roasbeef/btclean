import BtcLean.Impl.ISA.X86.EngineRested

/-!
  # The model of an x86-64 engine with new hashes

  If the caller passes no cached hashes, then NewEngine stores a pointer to new
  hashes at the end. If the caller passes hashes, then it stores the pointer
  much earlier.

  Checked claims:
  * Both orders of the stores give the same engine.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.ISA.RV64.NewEngine (assigned stackStores tokenFields tokenizer txCopy withOutputs)

set_option maxRecDepth 32768

/-- The later store to the same place wins. -/
private theorem again (m : Memory) (a v w : Word) :
    storeLE 8 (storeLE 8 m a v) a w = storeLE 8 m a w := by
  funext x
  simp only [storeLE]
  split <;> rfl

/-- The pointer to the hashes moves before any store to another field. -/
private theorem early {m : Memory} {vm o w x : Word} {k : Nat}
    (apart : 104 ≤ o.toNat ∨ o.toNat + k ≤ 96) (fits : o.toNat + k ≤ 440) :
    storeLE 8 (storeLE k m (vm + o) w) (vm + 96) x =
      storeLE k (storeLE 8 m (vm + 96) x) (vm + o) w :=
  store_swap (by simp only [BitVec.reduceToNat]; omega) ⟨by decide, fits⟩

/-- The engine without a witness program. -/
private theorem closed_late (hash : Bool) (m : Memory) (vm pair script len cap : Word)
    (r : Nat → Word) (main alt x : Word) :
    storeLE 8 (closed hash m vm pair script len cap r main alt) (vm + 96) x =
      closed hash m vm pair script len cap (hashed r x) main alt := by
  have whole : storeLE 8 (completed m vm pair script len cap r main alt) (vm + 96) x =
      completed m vm pair script len cap (hashed r x) main alt := by
    simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil, tokenModel,
      tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel, BitVec.reduceAdd,
      early]
    unfold assigned
    split <;> simp (disch := decide) only [fields, early, again, hashed, Nat.reduceEqDiff,
      ↓reduceIte]
  cases hash
  · exact whole
  · refine Eq.trans ?_ (congrArg (mark · vm) whole)
    simp (disch := decide) only [closed, Bool.cond_true, mark, early]

/-- The engine of a caller without hashes is the engine of a caller that passes the hashes at
`x`. -/
theorem late_model (hash : Bool) (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt x : Word) (g : ProgramWords) (q n : Word) :
    storeLE 8 (withOutputs (helped (some g) (closed hash m vm pair script len cap r main alt) vm) vm
        q n n) (vm + 96) x =
      built hash m vm pair script len cap (hashed r x) main alt (some g) (q, n) := by
  rw [built, ← closed_late]
  simp (disch := decide) only [holding, helped, Option.elim_some, withOutputs,
    RV64.BuildWitness.stored, early]

end BtcLean.Impl.ISA.X86.NewEngine
