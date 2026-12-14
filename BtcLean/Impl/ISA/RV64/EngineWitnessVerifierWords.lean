import BtcLean.Impl.ISA.RV64.EngineWitnessLockedVerifier

/-!
  # The stripped transaction words in the RV64 engine

  Checked claims:
  * Each of the eight caller words at x13 reaches the corresponding
    word at offset eight in the engine allocated by NewEngine.
  * CHECKSIG still sees these words and the selected input index.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The prefix ending before the active script index is disjoint from
every engine slot modified by the unlocking or locking script. -/
theorem prefixFixed (off : Word) (n : Nat) (fit : off.toNat + n ≤ 152) :
    LockRead (window 0) (window 1) (window 0 + off) n := by
  refine ⟨.inl ⟨off.toNat, by omega, by simp [word]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simpa [word] using
      (show DisjointRead _ _ (window 0) 152 from
        separate (by decide) (by decide) (by decide)).field off.toNat n fit

/-- Each read in the fixed engine prefix agrees with the initialized object. -/
theorem FromConstructor.prefix (held : FromConstructor m i sig h heap)
    (off : Word) (n : Nat) (fit : off.toNat + n ≤ 152) :
    let r := Split.regs i (Script.payToPubKeyHashScript h)
    let model := completed m (window 0) (window 1) 0xc000 (word sig.length)
      (word sig.length) r (window 2) (window 3)
    readLE heap (window 0 + off) n = readLE model (window 0 + off) n := by
  obtain ⟨_, ⟨_, _, _, _, success⟩, fields, _⟩ := held
  exact (fields _ _ (prefixFixed off n fit)).trans
    ((returnedFrame success).bytes.read off n (by omega))

/-- The selected-index store at offset 72 preserves all eight transaction words. -/
theorem completedWord (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) (j : Nat) (hj : j < 8) :
    readLE (completed m vm pair script len cap r main alt) (vm + (8 + word (8 * j))) 8 =
      readLE m (r 13 + word (8 * j)) 8 := by
  interval_cases j <;>
    simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
      word, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, DisjointRead.read_field,
      Scan.read_eight]

/-- The selected input index and the complete header still refer to
the original transaction, including outputs and lock time. -/
theorem FromConstructor.transaction (held : FromConstructor m i sig h heap) :
    readLE heap (window 0 + 72) 8 = word i ∧
      ∀ j, j < 8 → readLE heap (window 0 + 8 + word (8 * j)) 8 =
        readLE m (0x2000 + word (8 * j)) 8 := by
  let r := Split.regs i (Script.payToPubKeyHashScript h)
  constructor
  · rw [held.prefix 72 8 (by decide)]
    exact (completed_input m (window 0) (window 1) 0xc000 (word sig.length) (word sig.length)
      r (window 2) (window 3)).1
  intro j hj
  rw [BitVec.add_assoc, held.prefix _ _ (by interval_cases j <;> decide)]
  exact completedWord m _ _ _ _ _ r _ _ j hj

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
