import BtcLean.Impl.ISA.X86.ExecuteSaved

/-!
  # Restoring the x86-64 Script state after the first conversion

  The calls use the same engine layout as RV64. The saved words
  and address of the next link differ. After the two script headers
  are exhausted, the surviving main stack determines the verdict.

  Checked claims:
  * Step sees a plain second script and one nil slice after OP_0.
  * Completing Step preserves the stack item and the caller's frame.
  * The final condition call retains the outer links and the engine.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt txCopy tokenizer tokenFields stackStores assigned)
open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed finished_header)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf len capacity : Word} {s t : State}

/-- At a plain script boundary the remaining data includes the
callers, the engine index, the one item and the protected inputs. -/
def StepData (live : Word → Prop) (m : Memory)
    (old vm main bp ra buf len capacity index : Word) (out : Memory) : Prop :=
  SavedCalls out (child old) vm bp ra ∧ Plain out vm index ∧
  SliceAt out (vm + 288) main 1 1003 ∧ SliceAt out main buf len capacity ∧
  Preserved live old 296 m out

/-- Before the first opcode, the second script has no P2SH,
witness or Taproot context. -/
theorem initialPlain (h : Success p live old fs vm pair m r script 0 cap main alt s) :
    Plain s.mem vm 1 := by
  have data := returnedFrame h
  simp (disch := decide) only [Plain, data.bytes.read, completed, txCopy,
    List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel,
    mainModel, stackStores, scriptsModel, assigned, ite_true, eq_self, fields,
    DisjointRead.read_field, Scan.read_eight]
  simp [readLE]

/-- After the call the engine still holds the constructor's plain
second script fields. -/
theorem Dropped.plain
    (req : Dropped protect (beforeDrop (afterZero s.mem (child old) vm main (r 5) ra)
      (child old) vm) (child old) fs g t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (regions : DropLive live protect old vm main) (clear : Clear old vm 440) :
    Plain t.mem vm 1 := by
  have original (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (depth : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
      (token : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE (afterZero s.mem (child old) vm main (r 5) ra) (vm + off) n =
        readLE s.mem (vm + off) n := by
    have frame : DisjointRead (child old) 440 (vm + off) n := by
      simpa using (separate clear).field off.toNat n fits
    exact (afterZero_engine h clear fits depth ra).trans
      ((afterNext_read (frame.storeField 112 8 (by decide)) (DisjointRead.atOffsets vm token)
        _ _).trans (prefix_framed _ _ _ _ _ _ _ frame))
  simp (disch := decide) only [Plain, req.engine regions clear, original]
  exact initialPlain h

/-- The saved callers, plain script fields, nil element and original
live inputs survive the conversion that boxed error 28. -/
theorem Dropped.zeroData
    (req : Dropped protect (beforeDrop (afterZero s.mem (child old) vm main (r 5) ra)
      (child old) vm) (child old) fs g t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (regions : DropLive live protect old vm main) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440) (free : StackClear live old) :
    StepData live m old vm main (r 5) ra 0 0 0 1 t.mem := by
  have slots := afterZero_saved (separate clear) item s.mem (r 5) ra
  have apart := itemEngine h
  obtain ⟨head, nil⟩ := afterZero_fields h clear ra
  refine ⟨req.saved regions clear slots, req.plain h regions clear, ?_, ?_,
    req.kept regions free (afterZero_kept h free ra)
      (fun _ _ alive => (returnedFrame h).engine.apart alive)⟩
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, req.engine regions clear]
    simpa only [SliceAt, BitVec.add_assoc] using head
  simp (disch := decide) only [SliceAt, req.item regions item apart]
  exact nil

/-- The same four writes complete a plain script on both architectures.
They preserve the stack header, item, saved slots and live inputs. -/
theorem StepData.complete (data : StepData live m old vm main bp ra buf len capacity 1 heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (apart : DisjointRead main 24 vm 440) :
    StepData live m old vm main bp ra buf len capacity 2 (completedStep heap vm) := by
  obtain ⟨slots, plain, head, elem, kept⟩ := data
  have stores := completedStep_framed heap vm
  have keep (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (completedStep heap vm) (main + off) 8 = readLE heap (main + off) 8 :=
    stores _ _ (by simpa using apart.flip.field off.toNat 8 fits)
  refine ⟨slots.engine (separate clear) stores, plain.finished, finished_header head, ?_,
    engine.preserved kept stores⟩
  simp (disch := decide) only [SliceAt, keep]
  exact elem

/-- At the final condition call, the stack holds the new link and
the caller words still used by the loop and public wrapper. -/
def Outer (m : Memory) (sp bp ra : Word) : Prop :=
  readLE m (sp + 432) 8 = ra ∧ readLE m (sp + 424) 8 = bp ∧
  readLE m (sp + 408) 8 = btcdAMD64ExecuteBase + 48 ∧
  readLE m (sp + 400) 8 = sp + 424 ∧ readLE m (sp + 376) 8 = btcdAMD64ExecuteLoopBase + 56

/-- Both scripts are exhausted and the single item is available
for the truth test. -/
def FinalData (live : Word → Prop) (m : Memory)
    (old vm main bp ra buf len capacity : Word) (out : Memory) : Prop :=
  Outer out (child old) bp ra ∧ Plain out vm 2 ∧
  SliceAt out (vm + 288) main 1 1003 ∧ SliceAt out main buf len capacity ∧
  Preserved live old 296 m out

/-- Only the old Step link is overwritten by the final condition call. -/
theorem StepData.call (data : StepData live m old vm main bp ra buf len capacity 2 heap)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (free : StackClear live old) :
    FinalData live m old vm main bp ra buf len capacity (checkCall heap (child old)) := by
  obtain ⟨⟨a, b, c, d, _⟩, plain, head, elem, kept⟩ := data
  have slot := (separate clear).storeField 376 8 (by decide)
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE (checkCall heap (child old)) (vm + off) n = readLE heap (vm + off) n :=
    DisjointRead.read_store (by simpa using slot.field off.toNat n fits) _ _
  have slice := item.flip.storeField 376 8 (by decide)
  have same (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (checkCall heap (child old)) (main + off) 8 = readLE heap (main + off) 8 :=
    DisjointRead.read_store (by simpa using slice.field off.toNat 8 fits) _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [Outer, checkCall, DisjointRead.read_field, Scan.read_eight]
    exact ⟨a, b, c, d, trivial⟩
  · simp (disch := decide) only [Plain, keep]
    exact plain
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, keep]
    simpa only [SliceAt, BitVec.add_assoc] using head
  · simp (disch := decide) only [SliceAt, same]
    exact elem
  intro a n alive outside
  have sep := (separate (free a n alive outside)).storeField 376 8 (by decide)
  exact (sep.read_store _ _).trans (kept a n alive outside)

end BtcLean.Impl.ISA.X86.Execute
