import BtcLean.Impl.ISA.RV64.EngineRested

/-!
  # The fields of an RV64 engine with new hashes

  If the caller passes no cached hashes, then NewEngine stores a pointer to new
  hashes at the end. If the caller passes hashes, then it stores the pointer
  much earlier.

  Checked claims:
  * The late store gives the fields of an engine whose caller passed these hashes.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {m model : Memory} {r : Nat → Word} {vm pair script len cap main alt : Word} {hash : Bool}
  {g : Fin 4 → Word}

/-- The late store of the pointer `x` changes only its own field. -/
theorem Fields.hashes (x : Word)
    (h : Fields m r vm pair script len cap main alt hash g model) :
    Fields m (hashed r x) vm pair script len cap main alt hash g
      (storeLE 8 model (vm + 96) x) where
  zeros := by simpa (disch := decide) only [DisjointRead.read_field] using h.zeros
  flags := by
    simp (disch := decide) only [DisjointRead.read_field]
    exact h.flags
  index := by
    simp (disch := decide) only [DisjointRead.read_field]
    exact h.index
  tx k := by
    refine Eq.trans ?_ (h.tx k)
    fin_cases k <;> simp (disch := decide) only [word, DisjointRead.read_field]
  caches := by
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
    exact ⟨h.caches.1, rfl, h.caches.2.2⟩
  fresh := by
    have := h.fresh
    simp only [Scan.Fresh, BitVec.add_assoc] at this ⊢
    simp (disch := decide) only [DisjointRead.read_field]
    exact this
  list := by
    have := h.list
    simp only [SliceAt, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [DisjointRead.read_field] using this
  empty := by
    have := h.empty
    simp only [SliceAt, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [DisjointRead.read_field] using this
  mark := by simpa (disch := decide) only [DisjointRead.read_field] using h.mark
  program k := by
    rw [← h.program k]
    fin_cases k <;> simp (disch := decide) only [word, DisjointRead.read_field]

end BtcLean.Impl.ISA.RV64.NewEngine
