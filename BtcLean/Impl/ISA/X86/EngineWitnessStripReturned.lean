import BtcLean.Impl.ISA.X86.EngineWitnessStripResume

/-!
  # Retiring the separator filter's caller link

  Checked claims:
  * The original input slice is reloaded when Next reports exhaustion
    and no output buffer was needed.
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

/-- The filter reaches +117 in the signing caller with the same slice. -/
structure StripReturned (ptr : Word) (code : List UInt8) (s t : State) : Prop where
  /-- The last instruction is a checked RET. -/
  ret : Returns permissions s (· = t)
  /-- The saved link is the next PC. -/
  pc : t.pc = btcdAMD64CalcSignatureHashBase + 117
  /-- The signing frame and reserved Go registers are restored. -/
  caller : t.regs 4 = signingSP + 8 ∧ t.regs 5 = signingSP + 240 ∧ t.regs 14 = 0x6000 ∧
    t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The TLS base is unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- The three result registers again carry the entire input slice. -/
  args : t.regs 0 = ptr ∧ t.regs 3 = word code.length ∧ t.regs 1 = 25
  /-- All writes remain inside the combined frame. -/
  frame : StripFrame s.mem t.mem
  /-- The script and linked images are intact. -/
  view : StripView ptr code t.mem

/-- The nil output pointer selects a reload from the original slice header. -/
theorem StripReply.finish (answer : StripReply ptr code s t 0) :
    ∃ u, StripReturned ptr code t u := by
  obtain ⟨bp, link, data, size, cap, _⟩ := answer.slots
  have image := answer.view.strip
  obtain ⟨top, _, gor, l, h⟩ := answer.caller
  obtain ⟨last, u, path, decoded, step, pc, mem, sp, old, g, lo, hi, tls, ptr, len, max⟩ :=
    stripExit (r := t.regs) (f := t.flags) (fs := t.fsBase) image.1 image.2.1
      (readable (by decide)) top answer.result answer.empty.1 link
  rw [← answer.pc] at path
  refine ⟨u, ⟨last, u, path, decoded, step, rfl⟩, pc, ⟨sp, old.trans bp, g.trans gor,
    lo.trans l, hi.trans h⟩, tls, ⟨ptr.trans data, len.trans size, max.trans cap⟩, ?_, ?_⟩
  · rw [mem]
    exact fun _ _ _ => rfl
  rw [mem]
  exact answer.view

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
