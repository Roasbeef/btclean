import BtcLean.Impl.ISA.X86.EngineWitnessStripAt

/-!
  # The live local tokenizer at each checked call

  Checked claims:
  * The CALL and preceding stores preserve the current token cursor.
  * The first invocation starts at zero on exactly the deletion result.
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

variable {code : List UInt8} {pos : Nat}

private theorem keepInput (a : Word) (input : StripInput ptr code pos m)
    (view : StripView ptr code (stripPush m stripSP a)) :
    StripInput ptr code pos (stripPush m stripSP a) := by
  refine ⟨⟨?_, ?_, ?_, view.contents⟩, view.tables, ?_, ?_, view.disabled⟩
  all_goals
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [stripPush, DisjointRead.read_store]
  · exact input.view.basePtr
  · exact input.view.size
  · exact input.view.cursor
  · exact input.capacity
  exact input.clear

/-- Every invocation receives the same script and updated input. -/
theorem StripNext.state (push : StripNext s t)
    (view : StripView ptr code s.mem) (slots : StripSlots ptr code s.mem)
    (input : StripInput ptr code pos s.mem) : StripAt ptr code pos t := by
  have image := view.after push.frame
  obtain ⟨top, bp, g, _, lo, hi⟩ := push.caller
  refine ⟨push.pc, ?_, ⟨top, bp, g, lo, hi⟩, push.arg, image, ?_, slots.after push.low, ?_⟩
  · rw [push.mem, stripPush]
    exact readLE_store64 ..
  · rw [push.mem] at image ⊢
    exact keepInput _ input image
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [StripNil, push.mem, stripPush, DisjointRead.read_store, Scan.read_eight, true_and]

/-- The selected signing layout initializes the first filter iteration. -/
theorem StripNext.firstOfLayout {source : Memory} (push : StripNext s y)
    (entry : LegacyHashAt source body i h signature.data method j t u)
    (cut : SigningCut u v 107) (call : StripCall u v k) (mem : s.mem = stripMemory k)
    (layout : SigningLayout source body i input sig h) (size : h.length = 20) :
    StripAt (u.regs 0) (keyHashCode h signature.data) 0 y := by
  have start := cut.sourceOfLayout entry layout size call
  have frame : StripFrame k.mem s.mem := mem.symm ▸ stripMemory_frame
  have fresh := stripMemory_fresh (k := k)
  rw [← mem, call.slice.1, call.slice.2.1, call.slice.2.2, entry.extent.2.1,
    entry.extent.2.2] at fresh
  exact push.state (start.after frame) (mem.symm ▸ call.slots entry)
    (ISA.Scan.Fresh.input fresh frame start.apart
      (separate (by decide) (by decide) (by decide)) start.disabled start.contents start.tables)

/-- The first invocation reads the incoming program at position zero. -/
theorem StripNext.first (push : StripNext s y)
    (entry : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j t u)
    (cut : SigningCut u v 107) (call : StripCall u v k) (mem : s.mem = stripMemory k)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    StripAt (u.regs 0) (keyHashCode h signature.data) 0 y := by
  exact StripNext.firstOfLayout push entry cut call mem (.fixture entry.tx unlock size input) size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
