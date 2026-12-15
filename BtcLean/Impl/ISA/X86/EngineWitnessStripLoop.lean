import BtcLean.Impl.ISA.X86.EngineWitnessStripCall

/-!
  # Initializing the local tokenizer in removeOpcodeRaw

  Checked claims:
  * The checked guard, spill, clear and initialization blocks use
    the supplied program and the same caller frame.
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

/-- The caller and local stores before the first token lookup. -/
def stripMemory (k : State) : Memory :=
  let a := stripStartMem k.mem stripSP (k.regs 5) (k.regs 0)
  let b := stripSpills a stripSP k.regs
  let c := stripTailMem (stripHeadMem b stripSP) stripSP
  stripFieldsMem c stripSP (k.regs 0) (k.regs 3) (k.regs 1)

/-- The local object and nil output are ready for the first or a subsequent token. -/
structure StripLoop (s : State) : Prop where
  /-- The next block saves the output and calls Next. -/
  pc : s.pc = btcdAMD64RemoveOpcodeRawBase + 168
  /-- The output is nil and DX holds the receiver. -/
  ready : StripReady s.regs stripSP
  /-- The frame and reserved Go registers are intact. -/
  caller : s.regs 5 = stripSP + 192 ∧ s.regs 14 = 0x6000 ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0

/-- Entering the filter with the actual program reaches the loop
header after clearing and initializing its local tokenizer. -/
theorem StripCall.initialize (call : StripCall u v k) :
    ∃ s, CheckedTrace permissions k s ∧ StripLoop s ∧ s.fsBase = k.fsBase ∧
      s.mem = stripMemory k := by
  obtain ⟨mapped, ex, _⟩ := call.images.strip
  have write : UserSpan permissions.writable stripSP 240 := writable (by decide) (by decide)
  obtain ⟨top, _, thread, _, low, high⟩ := call.caller
  obtain ⟨_, a, step, pc, ax, bx, cx, di, _, _, sp, bp, gor, fs, lo, hi, mem⟩ :=
    stripStart (r := k.regs) (f := k.flags) (fs := k.fsBase) mapped ex write
      (by rw [thread]; exact readable (by decide)) (by rw [thread, call.guard]; decide)
      (top.trans (by decide))
  rw [← call.pc] at step
  obtain ⟨_, b, more, loc, save, same, tls⟩ :=
    stripSpill (r := a.regs) (f := a.flags) (fs := a.fsBase)
      (Eval.preserve step mapped ex) ex write sp (by rw [bx]; exact call.positive)
  rw [← pc] at more
  have ab := step.trans more
  obtain ⟨_, c, first, addr, head, regs, seg⟩ :=
    stripHead (r := b.regs) (f := b.flags) (fs := b.fsBase)
      (Eval.preserve ab mapped ex) ex write (by rw [same, sp])
      (by rw [same, lo, low]) (by rw [same, hi, high])
  rw [← loc] at first
  have ac := ab.trans first
  obtain ⟨_, d, last, atTail, tail, rs, base⟩ :=
    stripTail (r := c.regs) (f := c.flags) (fs := c.fsBase)
      (Eval.preserve ac mapped ex) ex write (by rw [regs]; rfl)
      (by rw [regs, same]; exact lo.trans low) (by rw [regs, same]; exact hi.trans high)
  rw [← addr] at last
  have ad := ac.trans last
  obtain ⟨_, e, set, atFields, fields, re, te⟩ :=
    stripFields (r := d.regs) (f := d.flags) (fs := d.fsBase)
      (Eval.preserve ad mapped ex) ex write (by rw [rs, regs, same]; exact sp)
  rw [← atTail] at set
  have ae := ad.trans set
  obtain ⟨_, s, run, done, heap, ready, fp, g, l, h, endSeg⟩ :=
    stripReady (r := e.regs) (f := e.flags) (fs := e.fsBase)
      (Eval.preserve ae mapped ex) ex (by rw [re, rs, regs, same]; exact sp)
      (by rw [re, rs, regs]; rfl)
  rw [← atFields] at run
  refine ⟨s, ae.trans run, ⟨done, ready, ?_⟩, ?_, ?_⟩
  · rw [fp, g, l, h, re, rs, regs, same]
    exact ⟨bp, gor.trans thread, lo.trans low, hi.trans high⟩
  · rw [endSeg, te, base, seg, tls, fs]
  rw [heap, fields, tail, head, save, mem, rs, regs, same]
  simp only [stripMemory, stripSpills, put, ax, bx, cx, di]
  rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
