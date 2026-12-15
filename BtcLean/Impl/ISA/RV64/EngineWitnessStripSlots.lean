import BtcLean.Impl.ISA.RV64.EngineWitnessStripSource

/-!
  # The RV64 separator filter's saved arguments and initial cursor

  Checked claims:
  * Clearing and filling the local tokenizer preserves the link,
    three argument words and the low separator byte.
  * The resulting script view starts at offset zero with no error.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

variable {r : Nat → Word}

/-- The filter keeps the caller link, original program and target byte
above the tokenizer's writable range. -/
def StripSlots (ptr : Word) (code : List UInt8) (m : Memory) : Prop :=
  readLE m stripSP 8 = btcdRV64CalcSignatureHashBase + 124 ∧
  readLE m (stripSP + 200) 8 = ptr ∧
  readLE m (stripSP + 208) 8 = word code.length ∧
  readLE m (stripSP + 216) 8 = 25 ∧
  readLE m (stripSP + 224) 1 = 171

/-- The filter sets the four fields after clearing the 88-byte local. -/
def stripInitialized (m : Memory) (r : Nat → Word) : Memory :=
  stripInit (storeLE 88 (stripSaved m stripSP r) stripTok 0) stripSP (r 10) (r 11) (r 12)

/-- All stores stay within the filter's frame and miss the signing link. -/
theorem stripInitialized_frame : StripFrame m (stripInitialized m r) := by
  apply StripFrame.localFrame
  · unfold stripInitialized stripInit stripTok
    iterate 5 apply Framed.write (by decide)
    exact stripSaved_frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [stripInitialized, stripInit, stripSaved, DisjointRead.read_store]

/-- The separator spill holds byte 171 and the initial cursor
is zero on the original script with capacity 25. -/
theorem stripInitialized_fields
    (link : r 1 = btcdRV64CalcSignatureHashBase + 124)
    (len : r 11 = word code.length) (cap : r 12 = 25) (op : r 13 = -85) :
    StripSlots (r 10) code (stripInitialized m r) ∧
    Scan.Fresh (stripInitialized m r) stripTok (r 10) (word code.length) 25 := by
  constructor
  · simp (disch := first | apply separate <;> decide | fail) only
      [StripSlots, stripInitialized, stripInit, stripSaved, DisjointRead.read_store,
        Scan.read_eight, link, len, cap, op]
    refine ⟨?_, trivial, trivial, trivial, ?_⟩
    · exact readLE_store64 ..
    simp (config := { decide := true }) only [readLE, storeLE, ↓reduceIte]
  rw [← len, ← cap]
  have fresh := tokenizer_fresh (stripSaved m stripSP r) (stripSP - 88) (r 10) (r 11) (r 12)
  simp only [stripInitialized, stripInit, stripTok, tokenizer, tokenFields,
    BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat] at fresh ⊢
  exact fresh

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
