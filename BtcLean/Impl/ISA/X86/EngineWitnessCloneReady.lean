import BtcLean.Impl.ISA.X86.EngineWitnessCloneEntry
import BtcLean.Impl.ISA.X86.ExecuteCloneAfter

/-!
  # The cleared transaction-copy frame

  Checked claims:
  * The stack check, saves and four vector stores reach the first
    load of the input count without touching any transaction field.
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

/-- The copy helper uses this stack position for its calls. -/
def cloneSP : Word := signingSP - 240

/-- At +58 the helper has saved the signing BP and engine pointer,
then cleared the first 64-byte local transaction. -/
def cloneInitial (m : Memory) : Memory :=
  cloneClearMem (cloneStartMem m cloneSP (signingSP + 240) (window 0 + 8)) cloneSP

/-- The prologue touches only the measured 256-byte caller area. -/
theorem cloneInitial_frame : Framed m (cloneInitial m) cloneSP 256 := by
  unfold cloneInitial cloneClearMem clearPair cloneStartMem
  iterate 10 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The checked prologue and local clears retain AX for the input count. -/
theorem CloneAt.ready (entry : CloneAt body i method ptr code t a) :
    ∃ b, CheckedTrace permissions a b ∧ b.pc = btcdAMD64ShallowCopyTxBase + 58 ∧
      b.regs 4 = cloneSP + 8 ∧ b.regs 5 = cloneSP + 232 ∧ b.regs 14 = 0x6000 ∧
      b.fsBase = a.fsBase ∧ b.regs 46 = 0 ∧ b.regs 47 = 0 ∧ b.regs 0 = window 0 + 8 ∧
      b.mem = cloneInitial a.mem := by
  obtain ⟨image, ex, _⟩ := entry.clone
  obtain ⟨top, old, gor, _, lo, hi⟩ := entry.call.caller
  have write : UserSpan permissions.writable cloneSP 256 := writable (by decide) (by decide)
  obtain ⟨_, c, start, pc, ax, sp, bp, g, tls, l, h, mem⟩ :=
    cloneStart (r := a.regs) (f := a.flags) (fs := a.fsBase) image ex write
      (by rw [gor]; exact readable (by decide))
      (by rw [gor, entry.guard]; decide) top
  rw [← entry.call.pc] at start
  obtain ⟨_, b, step, loc, cleared, regs, seg⟩ :=
    cloneClear (f := c.flags) (fs := c.fsBase) (Eval.preserve start image ex) ex write sp
      (l.trans lo) (h.trans hi)
  rw [← pc] at step
  refine ⟨b, start.trans step, loc, ?_⟩
  rw [regs, cleared, mem, old, entry.call.arg]
  exact ⟨sp, bp, g.trans gor, seg.trans tls, l.trans lo, h.trans hi, ax.trans entry.call.arg, rfl⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
