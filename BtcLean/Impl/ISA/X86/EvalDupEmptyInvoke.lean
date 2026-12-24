import BtcLean.Impl.ISA.X86.EvalDupEmptySource
import BtcLean.Impl.ISA.X86.EvalEmptyFull

/-!
  # From an empty top slot to the x86-64 growth helper

  One checked path clears the temporary, bypasses both copy routes and
  calls the growth helper with the full stack.

  Checked claims:
  * Only the temporary header and the return link change before the call.
  * The helper inputs come from the same caller and full array.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove GrowthInputs)
open StackItems (Items withItems Contents)
open VectorFrame (zeroAdd addZero)
open Payload (NullCalls NullService withBuffer sparePrepared sparePrepared_frame)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m out : Memory} {f : Flags} {r : Nat → Word}
  {bias sp low fs canary stack old array script a : Word} {count n : Nat} {s t u : State}
  {response : State → Option State} {items : Items}

/-- Before the helper runs, only the temporary header and the pushed
link can differ from the entry memory. -/
def EmptyKept (sp : Word) (m out : Memory) : Prop :=
  ∀ a k, DisjointRead (sp - 8) 8 a k → DisjointRead (sp + 736#64) 24 a k →
    readLE out a k = readLE m a k

private theorem clearedFrame (m : Memory) (sp : Word) :
    Scan.Framed m (cleared m sp) (sp + 736#64) 24 := by
  have shift8 : sp + 744#64 = sp + 736#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have shift16 : sp + 752#64 = sp + 736#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
  unfold cleared
  rw [shift8, shift16]
  apply Scan.Framed.write (by decide)
  apply Scan.Framed.write (by decide)
  have first := Scan.Framed.write (m := m) (heap := m) (sp := sp + 736#64) (size := 24)
    (off := 0) (width := 8) (v := 0) (by decide) (fun _ _ _ => rfl)
  simpa using first

private theorem setupFrame (m : Memory) (sp : Word) :
    Scan.Framed m (storeLE 8 (sparePrepared (cleared m sp) (sp + 736#64) 0 0)
      (sp + 744#64) 0) (sp + 736#64) 24 := by
  have shift8 : sp + 744#64 = sp + 736#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [shift8]
  apply Scan.Framed.write (by decide)
  exact fun x k gap => (sparePrepared_frame _ _ _ _ x k gap).trans (clearedFrame m sp x k gap)

private theorem setupHeader (m : Memory) (sp : Word) :
    Output.Header (storeLE 8 (sparePrepared m (sp + 736#64) 0 0) (sp + 744#64) 0)
      (sp + 736#64) 0 0 0 := by
  have zero : (0 : Word) + word 0 = 0 := rfl
  have head := published (ptr := 0) (n := 0)
    (Payload.spareInitial m (sp + 736#64) 0 0)
  rwa [zero] at head

private theorem growthPC (bias : Word) :
    site bias + -429472 = bias + coreAMD64StackCopyBase := by
  rw [site, BitVec.add_assoc, BitVec.add_assoc]
  rfl

/-- The handler reaches the growth helper with a null temporary and
the original full stack. -/
theorem emptyInvoke (env : EmptySource p live m bias sp low fs canary stack old count)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) :
    ∃ t, CheckedTrace p ⟨site bias, r, f, m, fs⟩ t ∧
      AtGrowth bias sp fs stack (r 12) (lastSlot old count) t ∧ EmptyKept sp m t.mem ∧
      Output.Header t.mem (sp + 736#64) 0 0 0 := by
  have fits : 6656 + 258 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code : Mapped (site bias) handler m := by
    rw [handler_eq]
    exact region_mapped env.image 6656 258
  have ex : UserSpan p.executable (site bias) handler.size := by
    rw [handler_eq]
    exact region_span env.exec fits
  have at1 : site bias + 1494 = bias + coreAMD64EvalScriptBase + 8150#64 := by
    rw [site, BitVec.add_assoc]
    rfl
  have at2 : site bias + 3007 = bias + coreAMD64EvalScriptBase + 9663#64 := by
    rw [site, BitVec.add_assoc]
    rfl
  have null := region_mapped env.image 8150 7
  have nullEx := region_span env.exec (show 8150 + 7 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [← null_eq, ← at1] at null nullEx
  have short := region_mapped env.image 9663 43
  have shortEx := region_span env.exec
    (show 9663 + 43 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [← short_eq, ← at2] at short shortEx
  have low1 : (site bias + 1494).toNat < 2 ^ 47 := by
    rw [at1]
    exact (env.exec.2 8150 (by decide +kernel)).1
  have low2 : (site bias + 3007).toNat < 2 ^ 47 := by
    rw [at2]
    exact (env.exec.2 9663 (by decide +kernel)).1
  have target : (site bias + -429472).toNat < 2 ^ 47 := by
    rw [growthPC, ← Eval.Copy.copyLocation,
      ← BitVec.add_zero (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6)]
    exact (env.caller.exec.2 0 (by decide +kernel)).1
  have away : DisjointRead (sp + 736#64) 24 (lastSlot old count) 24 := by
    rw [lastSlot_eq]
    exact ((env.storage.apart env.frame.2.2.1).flip.storeField 736 24 (by decide)).field _ _
      (by have := env.depth; omega)
  obtain ⟨_, ⟨pc1, r1, f1, m1, fs1⟩, path1, eq1, tls1, top1, bp1, len1, slot1, obj1, mem1⟩ :=
    emptyRequest (f := f) (fs := fs) code bp env.aligned env.frame.1 env.frame.2.1 env.arg
      env.caller.output.2.1 env.head env.read env.item low1 ex env.occupied
  dsimp only at eq1 tls1 top1 bp1 len1 slot1 obj1 mem1
  subst pc1 fs1 m1
  have item1 := env.item.after (out := cleared m sp) fun i hi =>
    clearedFrame m sp _ _ (away.field i 8 hi)
  obtain ⟨_, ⟨pc2, r2, f2, m2, fs2⟩, path2, eq2, tls2, top2, bp2, obj2, ptr2, len2, cmp2, mem2⟩ :=
    emptyPrepare (f := f1) (fs := fs) (preserve path1 null nullEx) (preserve path1 code ex)
      bp1 env.aligned len1 slot1 env.frame.2.1 env.read away item1 low2 nullEx ex
  dsimp only at eq2 tls2 top2 bp2 obj2 ptr2 len2 cmp2 mem2
  subst pc2 fs2 f2 m2
  have reach := path1.trans path2
  have prior : Scan.Framed m (sparePrepared (cleared m sp) (sp + 736#64) 0 0)
      (sp + 736#64) 24 := fun x k gap =>
    (sparePrepared_frame _ _ _ _ x k gap).trans (clearedFrame m sp x k gap)
  have outer := env.caller.output
  have arg := (prior _ _ (DisjointRead.atOffsets sp (by decide))).trans env.arg
  have head := env.head.after fun i hi =>
    prior _ _ ((env.frame.2.2.2.1.field 736 24 (by decide)).flip.field i 8 hi)
  obtain ⟨_, ⟨pc3, r3, f3, m3, fs3⟩, path3, eq3, tls3, top3, bp3, obj3, last3, mem3⟩ :=
    emptyPublish (fs := fs) (preserve reach short shortEx) bp2 ptr2 len2 env.frame.1
      env.frame.2.1 arg outer.2.1 head (ex.2 194 (by decide +kernel)).1 shortEx
  dsimp only at eq3 tls3 top3 bp3 obj3 last3 mem3
  subst pc3 fs3 m3
  have all := setupFrame m sp
  have arg3 := (all _ _ (DisjointRead.atOffsets sp (by decide))).trans env.arg
  obtain ⟨_, t, path4, eq4, tls4, top4, bp4, obj4, dst4, last4, src4, mem4⟩ :=
    emptyGrow (f := f3) (fs := fs) (preserve (reach.trans path3) code ex)
      (top3.trans (top2.trans (top1.trans top))) bp3 last3 env.frame.1 env.link.2 arg3 target ex
  have path := (reach.trans path3).trans path4
  rw [addZero] at path
  refine ⟨t, path, ⟨eq4.trans (growthPC bias), tls4, top4, bp4,
    obj4.trans (obj3.trans (obj2.trans obj1)), dst4, last4, src4, ?_⟩, ?_, ?_⟩
  · rw [mem4]
    exact Scan.read_eight ..
  · intro x k link gap
    rw [mem4, link.read_store]
    exact all x k gap
  rw [mem4]
  exact (setupHeader _ sp).after fun i hi =>
    (((Payload.spareLink sp).field 736 24 (by decide)).field i 8 hi).read_store ..

end BtcLean.Impl.ISA.X86.Eval.Dup
