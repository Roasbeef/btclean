import BtcLean.Impl.ISA.RV64.EngineWitnessCloneReturn

/-!
  # What the signing caller retains through the copy

  Checked claims:
  * The helper and its four allocator replies have retained the
    original method, input index and all three script slots.
  * Both candidate script buffers remain disjoint from the private
    frame and the four granted arrays.
  * All original transaction fields remain readable after return.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {y z j s : State} {h sig : List UInt8} {input : TxIn} {signature key : Script.Token}

/-- The return slots lie below the link in the signing frame. -/
theorem CloneReturn.kept (ret : CloneReturn body y z) : CloneFrame y.mem z.mem := by
  apply CloneFrame.stack _ (ret.frame _ _ (separate (by decide) (by decide) (by decide)))
  intro x n gap
  exact ret.frame x n (gap.storeField 72 64 (by decide))

/-- All three script fields, both forms of the method byte and
the selected transaction and input index reach the continuation. -/
theorem CloneFrame.slots (frame : CloneFrame c.mem m) (entry : CloneAt body i method ptr code t c) :
    CloneSlots ptr code.length i method m := by
  have same {x : Word} {n : Nat} (lo : signingSP.toNat + 16 ≤ x.toNat)
      (hi : x.toNat + n ≤ 0x4070000) : readLE m x n = readLE c.mem x n :=
    frame.1 _ _ (readable hi) (separate (by decide) (hi.trans (by decide)) (.inl lo))
  unfold CloneSlots
  rw [frame.2]
  simp (disch := decide) only [same]
  exact entry.slots

/-- Whichever source the actual deletion selected, the signing script
still has every one of its measured bytes after the helper returns. -/
theorem CloneFrame.program (frame : CloneFrame c.mem m)
    (entry : CloneAt body i method ptr code t c)
    (store : ptr = (if signature.data = h then deletionPtr else 0x9000))
    (fit : code.length ≤ 25) (k : Nat) (hk : k < code.length) :
    m (ptr + word k) = code[k].toBitVec := by
  refine (frame.1.byte ?_ ?_ hk).trans (entry.program k hk)
  · rw [store]
    split <;> exact readable ((Nat.add_le_add_left fit _).trans (by decide))
  rw [store]
  split <;> exact separate (by decide) ((Nat.add_le_add_left fit _).trans (by decide))
    (.inl (by decide))

/-- The signing layout recovers the selected body after the preserved transaction reads. -/
theorem CloneFrame.bodyAtOfLayout {source : Memory} (frame : CloneFrame c.mem m)
    (entry : CloneAt body i method ptr code t c)
    (exit : StripReturned ptr code v t) (cut : SigningCut u v 116)
    (site : LegacyHashAt source body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source body i input sig h) :
    TxFixture.BodyAt m (window 0 + 8) i body := by
  have hold := transactionKept (site.kept.trans ((entry.call.kept exit cut).trans frame.kept))
  have tx := layout.bodyAt selected script hold
  apply tx.moved
  intro k hk
  refine Eq.trans ?_ (entry.tx.sameHeader tx k hk)
  rw [entry.call.arg]
  apply frame.1
  · interval_cases k <;> exact readable (by decide)
  interval_cases k <;> exact separate (by decide) (by decide) (by decide)

/-- The original transaction with all its nested scripts remains
available through the same receiver after the helper returns. -/
theorem CloneFrame.bodyAt (frame : CloneFrame c.mem m)
    (entry : CloneAt body i method ptr code t c)
    (exit : StripReturned ptr code v t) (cut : SigningCut u v 116)
    (site : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt m (window 0 + 8) i body := by
  exact CloneFrame.bodyAtOfLayout frame entry exit cut site selected script
    (.fixture site.tx unlock size input)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
