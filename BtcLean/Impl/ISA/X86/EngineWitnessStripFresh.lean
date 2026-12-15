import BtcLean.Impl.ISA.X86.EngineWitnessStripSource

/-!
  # Initializing the filter slice and cursor

  Checked claims:
  * The overlapping stores clear the cursor, error interface and ordinal
    before setting the latter to minus one.
  * The local writes stay within the filter frame.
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

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

open BtcLean.Impl.Btcd.RiscV (readLE_store32)
open BtcLean.Impl.ISA.Scan (Fresh high_zero read_eight)

/-- Initializing the receiver preserves every read outside the tokenizer
and filter frame. -/
theorem stripMemory_frame : StripFrame k.mem (stripMemory k) := by
  apply StripFrame.localFrame
  unfold stripMemory stripFieldsMem stripTailMem stripHeadMem clearPair stripSpills stripStartMem
  iterate 22 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The two vector groups and the four field stores yield the fresh
tokenizer on the original, possibly shortened, script slice. -/
theorem stripMemory_fresh :
    Fresh (stripMemory k) stripTok (k.regs 0) (k.regs 3) (k.regs 1) := by
  unfold Fresh stripMemory stripTok stripFieldsMem stripTailMem stripHeadMem clearPair
  simp (disch := decide) only [word, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, read_eight, readLE_store32, true_and]
  refine ⟨?_, rfl, trivial⟩
  rw [show stripSP + 116#64 = stripSP + 112#64 + 4 by rw [BitVec.add_assoc]; rfl]
  exact high_zero _ _

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
