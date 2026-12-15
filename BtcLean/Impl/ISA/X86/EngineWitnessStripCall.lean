import BtcLean.Impl.ISA.X86.EngineWitnessSigningImages
import BtcLean.Impl.ISA.X86.EngineWitnessSigningSelect
import BtcLean.Impl.ISA.X86.ExecuteStripNext

/-!
  # Passing the measured script code to removeOpcodeRaw

  Checked claims:
  * The ordinary signing path invokes the linked separator filter with
    the complete returned slice, a nonzero size and opcode 171.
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

/-- The checked stack pointer when the filter calls Next. -/
def stripSP : Word := signingSP - 200

/-- The measured call uses the actual signing arguments and guard. -/
structure StripCall (u v k : State) : Prop where
  /-- The ordinary branch reaches the call target directly. -/
  trace : CheckedTrace permissions v k
  /-- Execution has arrived at the linked code. -/
  pc : k.pc = btcdAMD64RemoveOpcodeRawBase
  /-- The slice is exactly the one obtained from signature removal. -/
  slice : k.regs 0 = u.regs 0 ∧ k.regs 3 = u.regs 3 ∧ k.regs 1 = u.regs 1
  /-- Neither of the two possible programs is empty. -/
  positive : k.regs 3 ≠ 0
  /-- The operand is the zero-extended result of the 32-bit MOV. -/
  arg : k.regs 7 = 0xffffffab
  /-- The frame and reserved registers belong to the original caller. -/
  caller : k.regs 4 = signingSP ∧ k.regs 5 = signingSP + 240 ∧ k.regs 14 = 0x6000 ∧
    k.fsBase = v.fsBase ∧ k.regs 46 = 0 ∧ k.regs 47 = 0
  /-- The guard word still comes from the constructor. -/
  guard : readLE k.mem (0x6000 + 16) 8 = 0x7000
  /-- Only the pushed continuation modifies memory. -/
  mem : k.mem = storeLE 8 v.mem signingSP (btcdAMD64CalcSignatureHashBase + 117)
  /-- The two helpers and all earlier signing resources are still installed. -/
  images : SigningImages k.mem

/-- The live linked call preserves the selected program and the Go guard. -/
theorem SigningCut.filter (cut : SigningCut u v 107)
    (entry : LegacyHashAt m body i h bytes method j t u)
    (code : SigningImages v.mem) (size : h.length = 20) :
    ∃ k, StripCall u v k := by
  have image := entry.code.after cut.kept
  obtain ⟨_, k, path, pc, sp, bp, g, fs, lo, hi, ax, bx, cx, arg, mem⟩ :=
    stripCall (f := v.flags) (fs := v.fsBase) (r := v.regs) image.1 image.2.1
      (writable (by decide) (by decide)) cut.caller.1
  rw [← cut.pc] at path
  obtain ⟨_, stack, thread, _, lower, upper⟩ := cut.caller
  obtain ⟨_, _, gor, low, high⟩ := entry.call.caller
  have keep : Core.Heap.Preserved live old 296 v.mem k.mem := by
    intro a n held gap
    rw [mem]
    exact DisjointRead.read_store (outside (by decide) (by decide) held gap) _ _
  refine ⟨k, path, pc, ⟨ax.trans cut.script.1, bx.trans cut.script.2.1,
    cx.trans cut.script.2.2⟩, ?_, arg, ⟨sp, bp.trans stack, g.trans (thread.trans gor), fs,
      lo.trans (lower.trans low), hi.trans (upper.trans high)⟩, ?_, mem, code.after keep⟩
  · rw [bx, cut.script.2.1, entry.extent.2.1, keyHashCode]
    split
    · decide
    rw [keyHashLength size]
    decide
  rw [mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    cut.mem, signingSaved_frame _ _ (separate (by decide) (by decide) (by decide)), entry.guard]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
