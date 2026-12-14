import BtcLean.Impl.ISA.X86.EngineWitnessVerifierWords

/-!
  # The x86-64 legacy script selection

  Checked claims:
  * The engine points to the original two script slices at the verifier entry.
  * Script index one comes from the charged handler and the code separator stays zero.
  * Both original cache argument words are zero.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

open RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)

/-- The constructor's fixed header and the two installed slices survive the
execution of both scripts. The last code separator was reset at the switch. -/
theorem FromConstructor.scripts (held : FromConstructor m i sig h heap)
    (size : h.length = 20) :
    SliceAt heap (window 0 + 128) (window 1) 2 2 ∧
    SliceAt heap (window 1) 0xc000 (word sig.length) (word sig.length) ∧
    SliceAt heap (window 1 + 24) 0x9000 25 25 ∧ readLE heap (window 0 + 168) 8 = 0 := by
  obtain ⟨s, ⟨_, _, _, _, success⟩, fields, sep⟩ := held
  have model := returnedFrame success
  have same (off : Nat) (limit : off + 8 ≤ 48) :
      readLE heap (window 1 + word off) 8 = readLE s.mem (window 1 + word off) 8 := by
    apply fields
    refine ⟨.inr ⟨off, limit, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact (show DisjointRead _ _ (window 1) 48 from
      separate (by decide) (by decide) (by decide)).field off 8 limit
  have header (off : Nat) (limit : off + 8 ≤ 24) :
      readLE heap (window 0 + 128 + word off) 8 = readLE s.mem (window 0 + 128 + word off) 8 := by
    apply fields
    refine ⟨.inl ⟨128 + off, by omega, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
      rfl
    all_goals exact (show DisjointRead _ _ (window 0 + 128) 24 from
      separate (by decide) (by decide) (by decide)).field off 8 limit
  have head := success.headers.1
  have first := model.unlocking
  have second : SliceAt s.mem (window 1 + 24) 0x9000
      (word (Script.payToPubKeyHashScript h).length)
      (word (Script.payToPubKeyHashScript h).length) := model.locking
  rw [keyHashLength size] at second
  exact ⟨⟨(header 0 (by decide)).trans head.1, (header 8 (by decide)).trans head.2.1,
    (header 16 (by decide)).trans head.2.2⟩,
    ⟨(same 0 (by decide)).trans first.1, (same 8 (by decide)).trans first.2.1,
      (same 16 (by decide)).trans first.2.2⟩,
    ⟨(same 24 (by decide)).trans second.1, (same 32 (by decide)).trans second.2.1,
      (same 40 (by decide)).trans second.2.2⟩, sep⟩

/-- The legacy caller did not supply a signature or sighash cache. -/
theorem FromConstructor.caches (held : FromConstructor m i sig h heap) :
    readLE heap (window 0 + 88) 8 = 0 ∧ readLE heap (window 0 + 96) 8 = 0 := by
  rw [held.prefix 88 8 (by decide), held.prefix 96 8 (by decide)]
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel,
    DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field, Scan.read_eight]
  all_goals exact ⟨rfl, rfl⟩

/-- The final charged dispatch still selects the locking script after
the pops and constructor preparation. -/
theorem BaseVerifier.index (run : BaseVerifier m i sig h signature key s v)
    (call : CheckSigCall m sig h signature key z s) :
    readLE v.mem (window 0 + 152) 8 = 1 := by
  obtain ⟨_, _, _, _, jump, _, entry⟩ := call.1
  obtain ⟨t, pop, path⟩ := run.path
  have frame : DisjointRead checkFrame 1400 (window 0 + 152) 8 :=
    separate (by decide) (by decide) (by decide)
  exact (baseFrame path _ _ frame).trans
    ((pop.path.keep frame (separate (by decide) (by decide) (by decide))).trans
      ((entry.engine 152 8 (by decide)).trans jump.context.1))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
