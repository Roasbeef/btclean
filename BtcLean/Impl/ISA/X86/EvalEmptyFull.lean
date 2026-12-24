import BtcLean.Impl.ISA.X86.EvalEmptyDispatch

/-!
  # An empty push grows a full x86-64 interpreter stack

  The linked helper allocates a doubled header array, relocates the old
  headers and deletes the old array. The interpreter then compares the
  new depth to the limit of 1,000 items.

  Checked claims:
  * The new top slot holds three null pointers.
  * Every older header keeps its index and the reader is unchanged.
  * The interpreter resumes with its frame and script pointer intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m : Memory} {f : Flags}
  {r : Nat → Word} {bias sp low fs canary stack old array buf script : Word}
  {op : UInt8} {d cap : Nat} {s t u : State} {response : State → Option State}

/-- The calls of an empty insertion are one array request, the relocation,
one release at the old size and the checked return. -/
def NullCalls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias low old array : Word) (d : Nat) (s t : State) : Prop :=
  let base := bias + coreAMD64StackCopyBase
  let sp := low + 16
  ∃ moved back before,
    StackCopy.NullMove p (beforeMove live old d) response base sp array d s moved ∧
    StackCopy.ViaRelease p (withBuffer live array (48 * d)) response base sp old d moved back ∧
    CheckedTrace p back before ∧ firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before t

/-- The path from the successful empty read through the growth helper
back to the interpreter's depth test. -/
def NullVia (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias sp low fs stack old array : Word) (d : Nat) (s u : State) : Prop :=
  ∃ call back, CheckedTrace p s call ∧
    AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack (s.regs 12)
      (spareSlot old d) s.mem call ∧
    NullCalls p live response bias low old array d call back ∧ CheckedTrace p back u

/-- The services needed at the reached helper call are a fresh doubled
array and a release of the old one. -/
def NullService (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias low old : Word) (d : Nat) (s : State) : Prop :=
  ∀ call, CheckedTrace p s call →
    StackCopy.NullRuntime p (beforeMove live old d) response (bias + coreAMD64StackCopyBase)
      (low + 16) d call ∧
    ∀ array t, StackCopy.ReleaseRuntime p (withBuffer live array (48 * d)) response
      (bias + coreAMD64StackCopyBase) (low + 16) old d t

/-- The helper postcondition relative to its pushed link implies the
relocation, frame and reader postcondition at the caller. -/
theorem NullInputs.result
    (env : NullInputs p live m bias sp low fs canary stack old buf d cap)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack script
      (spareSlot old d) m t)
    (post : StackCopy.Appended live t.regs (low + 16) fs old array 0 d t.mem [] u) :
    FullStack live sp low stack old array buf 0 d cap m u.mem [] := by
  obtain ⟨_, _, _, _, _, dst, _, _, _, state⟩ := call
  obtain ⟨_, _, _, head, item, moved, keep⟩ := post
  rw [dst] at head keep
  have effects : FullEffects live low stack m u.mem := by
    intro a n span safe away
    have link := safe.storeField 112 8 (by decide)
    rw [BitVec.add_assoc] at link
    rw [keep _ _ span (Output.narrow safe (by decide)) away, state]
    exact link.read_store _ _
  have frame (i k : Nat) (fits : i + k ≤ 1856) :=
    effects _ _ (env.frame.2.2.1.field i k fits)
      (((above env.caller.depth).storeField 16 120 (by decide)).field i k fits)
      (env.frame.2.2.2.field i k fits)
  have oldLink : DisjointRead (low + 128#64) 8 old (24 * d) := by
    have h := (env.storage.apart env.caller.frame).flip.storeField 112 8 (by decide)
    rw [BitVec.add_assoc] at h
    exact h
  refine ⟨?_, item, ?_, ⟨env.reader.1.after ?_, by simp⟩, frame, effects⟩
  · unfold spareSlot
    rw [← Nat.mul_assoc]
    exact head
  · intro i hi a b c before
    apply moved i hi a b c
    rw [state]
    exact before.after fun j hj =>
      ((oldLink.field (24 * i) 24 (by omega)).field j 8 hj).read_store _ _
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frame (288 + i) 8 (by omega)

/-- After RET the checked continuation computes the new depth and reaches
the limit test with the script pointer and all stack readbacks intact. -/
theorem NullInputs.resume
    (env : NullInputs p live m bias sp low fs canary stack old buf d cap)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack script
      (spareSlot old d) m t)
    (post : StackCopy.Appended live t.regs (low + 16) fs old array 0 d t.mem [] u) :
    ∃ v, CheckedTrace p u v ∧
      SpareReady (bias + coreAMD64EvalScriptBase) sp fs script d v ∧
      FullStack live sp low stack old array buf 0 d cap m v.mem [] := by
  have result := env.result call post
  have image : Mapped (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript u.mem := fun i hi =>
    (result.effects.byte env.text (textAway env.caller.write env.exec)
      (textAway env.caller.output.2.2.1 env.exec) hi).trans (env.image i hi)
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
