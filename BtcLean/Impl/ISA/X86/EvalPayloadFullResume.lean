import BtcLean.Impl.ISA.X86.EvalPayloadFullResult

/-!
  # Returning from the x86-64 full-stack insertion

  The helper restores the stack object in RBX, the saved script in R12
  and the frame registers. The continuation computes the new depth from
  the relocated iterators before checking the combined limit.

  Checked claims:
  * The caller reaches the same depth test as an in-place append.
  * The frame and relocated items are unchanged on that continuation.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays afterMove)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs canary stack old array ptr buf a : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token} {n d cap k : Nat}
  {s t u : State} {response : State → Option State}

variable {script : Word}

/-- After RET the checked continuation computes the new depth and reaches
the limit test with the script pointer and all stack readbacks intact. -/
theorem FullInputs.resume
    (env : FullInputs p live m bias sp low fs canary stack old buf d cap bytes)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack script
      (spareSlot old d) m t)
    (post : StackCopy.Appended live t.regs (low + 16) fs old array ptr d t.mem bytes u) :
    ∃ v, CheckedTrace p u v ∧
      SpareReady (bias + coreAMD64EvalScriptBase) sp fs script d v ∧
      FullStack live sp low stack old array buf ptr d cap m v.mem bytes := by
  have result := env.result call post
  have image := result.effects.mapped env env.image env.exec env.text
  obtain ⟨_, _, top, bp, saved, _, _, _, obj, state⟩ := call
  obtain ⟨pc, rs, flags, heap, seg⟩ := u
  obtain ⟨site, tls, restored, _⟩ := post
  dsimp only at site tls restored image result
  rw [state, top, pushLink, Scan.read_eight] at site
  subst pc seg
  have rsp : rs 4 = sp := by
    rw [restored.1, top, env.caller.depth, BitVec.add_assoc]
    rfl
  have fp := restored.2.2.1.trans bp
  have reg := restored.2.1.trans saved
  have scriptAt := restored.2.2.2.1.trans obj
  have fits : 1094 + 1190 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 1094 1190
  have ex := region_span env.exec fits
  rw [← Numeric.handler_eq] at code ex
  have target : spareBase bias + -410 = bias + coreAMD64EvalScriptBase + 684 := by
    rw [spareBase, BitVec.add_assoc]
    rfl
  have mark : (readLE heap (sp + 112#64) 4).truncate 32 = -1 :=
    (congrArg (BitVec.truncate 32) (result.frame 112 4 (by decide))).trans active
  obtain ⟨_, v, trace, addr, seg, same, cur, frame, depth, last, first, held⟩ :=
    Eval.Copy.copiedDepth (n := d + 1) (f := flags) (fs := fs) code rsp fp reg
      env.frame.1 env.frame.2.1 mark ((result.frame 320 8 (by decide)).trans env.alt.1)
      ((result.frame 328 8 (by decide)).trans env.alt.2) env.caller.output.2.1 result.head
      (by have := env.depth.2; omega)
      ((show (spareBase bias + -410).toNat < 2 ^ 47 by
        rw [target]
        exact (env.exec.2 684 (by decide +kernel)).1)) ex
  exact ⟨v, trace, ⟨addr.trans target, seg, cur, frame, depth, last, first, held.trans scriptAt⟩,
    same.symm ▸ result⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
