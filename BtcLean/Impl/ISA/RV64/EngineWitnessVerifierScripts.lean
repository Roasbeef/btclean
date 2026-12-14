import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierWords

/-!
  # Both scripts in the RV64 verifier's engine

  Checked claims:
  * The original two script slices and reset code separator persist.
  * The signature and hash cache pointers are both nil.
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

/-- The engine indexes the same two scripts as the caller. The locking
script is the full 25-byte legacy key-hash script with separator zero. -/
theorem FromConstructor.scripts (held : FromConstructor m i sig h heap)
    (size : h.length = 20) :
    SliceAt heap (window 0 + 128) (window 1) 2 2 ∧
    SliceAt heap (window 1) 0xc000 (word sig.length) (word sig.length) ∧
    SliceAt heap (window 1 + 24) 0x9000 25 25 ∧ readLE heap (window 0 + 168) 8 = 0 := by
  obtain ⟨s, ⟨_, _, _, _, success⟩, fields, sep⟩ := held
  have pair (off : Nat) (limit : off + 8 ≤ 48) :
      readLE heap (window 1 + word off) 8 = readLE s.mem (window 1 + word off) 8 := by
    apply fields
    refine ⟨.inr ⟨off, limit, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact (show DisjointRead _ _ (window 1) 48 from
      separate (by decide) (by decide) (by decide)).field off 8 limit
  have head := success.headers.1
  have frame := returnedFrame success
  have first := frame.unlocking
  have second : SliceAt s.mem (window 1 + 24) 0x9000
      (word (Script.payToPubKeyHashScript h).length)
      (word (Script.payToPubKeyHashScript h).length) := frame.locking
  rw [keyHashLength size] at second
  refine ⟨?_, ⟨(pair 0 (by decide)).trans first.1, (pair 8 (by decide)).trans first.2.1,
    (pair 16 (by decide)).trans first.2.2⟩,
    ⟨(pair 24 (by decide)).trans second.1, (pair 32 (by decide)).trans second.2.1,
      (pair 40 (by decide)).trans second.2.2⟩, sep⟩
  exact ⟨(fields _ _ (prefixFixed 128 8 (by decide))).trans head.1,
    (fields _ _ (prefixFixed 136 8 (by decide))).trans head.2.1,
    (fields _ _ (prefixFixed 144 8 (by decide))).trans head.2.2⟩

/-- The selected constructor's cache arguments were both nil. -/
theorem FromConstructor.caches (held : FromConstructor m i sig h heap) :
    readLE heap (window 0 + 88) 8 = 0 ∧ readLE heap (window 0 + 96) 8 = 0 := by
  rw [held.prefix 88 8 (by decide), held.prefix 96 8 (by decide)]
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel,
    DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field, Scan.read_eight]
  all_goals exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
