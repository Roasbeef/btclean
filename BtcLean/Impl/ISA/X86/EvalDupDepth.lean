import BtcLean.Impl.ISA.X86.EvalDupFrame
import BtcLean.Impl.ISA.X86.EvalLimit

/-!
  # x86-64 OP_DUP combined depth check

  The end pointer of the doubled array is 48 bytes past its
  start. The empty alternate stack contributes zero items.

  Checked claims:
  * After the temporary release, the linked limit check reaches
    the ordinary loop exit with the entire heap unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

open Payload (withBuffer FullCalls)
open StackCopy (bothArrays afterMove)

/-- The real depth check sees two stack entries and no alternate
items. It leaves memory and all live registers intact. -/
theorem depth (env : Source p live m bias sp low fs canary stack old buf bytes)
    (pc : s.pc = bias + coreAMD64EvalScriptBase + 638) (tls : s.fsBase = fs)
    (regs : Live sp script s.regs) (kept : Effects live low sp stack m s.mem)
    (pair : Pair stack array buf fresh bytes s.mem)
    (alt : readLE m (sp + 320#64) 8 = 0) (last : readLE m (sp + 328#64) 8 = 0) :
    ∃ t, CheckedTrace p s t ∧ t.pc = bias + coreAMD64EvalScriptBase + 723 ∧
      t.fsBase = fs ∧ Live sp script t.regs ∧ t.mem = s.mem := by
  obtain ⟨here, rs, fl, heap, seg⟩ := s
  dsimp only at pc tls regs kept pair
  subst here seg
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped (env.imageAfter kept env.image env.exec env.text) 0 2048
  have ex := region_span env.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have same := env.slot kept
  obtain ⟨_, t, test, next, memory, fsEq, keep⟩ :=
    limit (n := 2) (k := 0) (fs := fs) (f := fl) code regs.2.1 env.frame.1
      env.caller.output.2.1 ((same _ _ (by decide) (by decide)).trans env.arg)
      pair.1.1 pair.1.2.1 ((same _ _ (by decide) (by decide)).trans alt)
      ((same _ _ (by decide) (by decide)).trans last) (by decide) (by decide)
      (env.exec.2 8016 (by decide +kernel)).1 ex
  rw [ite_eq_right (by decide)] at next
  exact ⟨t, test, next, fsEq, ⟨(keep 4 (by decide)).trans regs.1,
    (keep 5 (by decide)).trans regs.2.1, (keep 12 (by decide)).trans regs.2.2⟩, memory⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
