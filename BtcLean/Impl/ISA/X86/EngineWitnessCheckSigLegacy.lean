import BtcLean.Impl.ISA.X86.EngineWitnessInstalledCheckSig
import BtcLean.Impl.ISA.X86.ExecuteCheckSigEnter

/-!
  # The selected x86-64 legacy CHECKSIG fields

  Checked claims:
  * A fixed engine field agrees with the original constructor model.
  * That model supplies the actual zero flags and absent witness and taproot
    pointers at the post-pop selection test.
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

/-- The completed constructor model determines each fixed engine read. -/
theorem FromConstructor.engine (held : FromConstructor m i sig h heap)
    (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
    (away : LockApart (window 0) (window 0 + off) n) :
    let r := Split.regs i (Script.payToPubKeyHashScript h)
    let model := completed m (window 0) (window 1) 0xc000 (word sig.length) (word sig.length)
      r (window 2) (window 3)
    readLE heap (window 0 + off) n = readLE model (window 0 + off) n := by
  obtain ⟨_, ⟨_, _, _, _, success⟩, fields, _⟩ := held
  have read : LockRead (window 0) (window 1) (window 0 + off) n :=
    ⟨.inl ⟨off.toNat, fits, by simp [word]⟩, away⟩
  exact (fields _ _ read).trans ((returnedFrame success).bytes.read off n fits)

/-- The constructor initialized neither witness path. Its flag word
is exactly the argument supplied by the selected script caller. -/
theorem FromConstructor.legacy (held : FromConstructor m i sig h heap) :
    readLE heap (window 0 + 392) 8 = 0 ∧ readLE heap (window 0 + 0) 4 = 0 ∧
      readLE heap (window 0 + 424) 8 = 0 := by
  rw [held.engine 392 8 (by decide) ?_, held.engine 0 4 (by decide) ?_,
    held.engine 424 8 (by decide) ?_]
  rotate_left
  iterate 3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact DisjointRead.atOffsets _ (by decide)
  refine ⟨completed_noWitness .., ?_, ?_⟩
  · simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
      tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
    exact stacksModel_flags (window 0) (window 1) (word sig.length)
      (Split.regs i (Script.payToPubKeyHashScript h)) (window 2) (window 3)
  · simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
      tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel,
      DisjointRead.read_field]
    unfold assigned
    split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
    all_goals simp [readLE]

/-- The two linked pops change only the depth and the CHECKSIG frame. -/
theorem FromConstructor.taken (held : FromConstructor m i sig h s.mem)
    (path : CheckTaken sig signature key s t) : FromConstructor m i sig h t.mem := by
  apply held.after
  intro a n read
  exact path.keep (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))) read.dup.2.2.2.2.2.1

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
