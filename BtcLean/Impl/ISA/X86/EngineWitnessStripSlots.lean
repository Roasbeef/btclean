import BtcLean.Impl.ISA.X86.EngineWitnessStripFresh

/-!
  # The x86-64 filter's saved program and caller

  Checked claims:
  * All saved words and the separator byte survive the local initialization.
  * Subsequent stores below the saved BP preserve these reads.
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

variable {code : List UInt8}

/-- These words remain above the tokenizer and its mutable output fields. -/
def StripSlots (ptr : Word) (code : List UInt8) (m : Memory) : Prop :=
  readLE m (stripSP + 192) 8 = signingSP + 240 ∧
  readLE m (stripSP + 200) 8 = btcdAMD64CalcSignatureHashBase + 117 ∧
  readLE m (stripSP + 208) 8 = ptr ∧
  readLE m (stripSP + 216) 8 = word code.length ∧
  readLE m (stripSP + 224) 8 = 25 ∧
  readLE m (stripSP + 232) 1 = 171

/-- The filter's loop and the nested Next do not overwrite the return
word or the high argument slots. -/
theorem StripSlots.after (slots : StripSlots ptr code m)
    (frame : Framed m heap (Next.frame stripSP) 304) : StripSlots ptr code heap := by
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [StripSlots, frame]
  exact slots

/-- After initialization, the saved BP, the return address and all four spills
retain their exact caller values. -/
theorem StripCall.slots (call : StripCall u v k)
    (entry : LegacyHashAt m body i h bytes method j t u) :
    StripSlots (u.regs 0) (keyHashCode h bytes) (stripMemory k) := by
  have link : readLE k.mem (stripSP + 200) 8 = btcdAMD64CalcSignatureHashBase + 117 := by
    rw [call.mem]
    exact readLE_store64 ..
  simp (disch := decide) only [StripSlots, stripMemory, stripFieldsMem, stripTailMem,
    stripHeadMem, clearPair, stripSpills, stripStartMem, DisjointRead.read_field,
    Scan.read_eight, call.caller.2.1, link, call.slice.1, call.slice.2.1, call.slice.2.2,
    entry.extent.2.1, entry.extent.2.2, call.arg, true_and]
  simp (config := { decide := true }) only [readLE, storeLE, ↓reduceIte]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
