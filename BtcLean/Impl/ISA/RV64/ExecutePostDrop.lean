import BtcLean.Impl.ISA.RV64.ExecuteSaved

/-!
  # The RV64 engine state after dropping an empty alternate stack

  The first push changes the tokenizer, main stack and opcode index.
  The conversion preserves the engine and the first stack element.
  The script dispatch reads the constructor's fields.

  Checked claims:
  * Step resumes on the second of two plain scripts without a
    witness program or a Taproot context.
  * The main stack still contains the single nil slice.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State}

/-- The script counter, header count and plain-script fields Step
and the final check use after the drop. -/
def Plain (m : Memory) (vm index : Word) : Prop :=
  readLE m (vm + 152) 8 = index ∧ readLE m (vm + 136) 8 = 2 ∧
  readLE m (vm + 82) 1 = 0 ∧ readLE m (vm + 392) 8 = 0 ∧ readLE m (vm + 424) 8 = 0

/-- An untouched field in the post-drop engine retains the constructor
model value if it misses all three modified areas. -/
theorem Dropped.original
    (req : Dropped protect (beforeDrop s.mem old vm main ra) (dropBase old) g t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (regions : DropLive live protect old vm main) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) {off : Word} {n : Nat}
    (fits : off.toNat + n ≤ 440)
    (index : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat)
    (depth : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
    (token : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
    readLE t.mem (vm + off) n =
      readLE (completed m vm pair script 0 cap r main alt) (vm + off) n := by
  obtain ⟨stack, slot⟩ := separate (clear.field fits)
  exact (req.engine regions clear fits).trans (((DisjointRead.atOffsets vm index).read_store
    _ _).trans ((afterZero_engine h clear frame fits depth ra).trans
      ((afterNext_read slot (DisjointRead.atOffsets vm token) _ _).trans
        ((prefix_framed _ _ _ _ _ _ stack).trans ((returnedFrame h).bytes.read off n fits)))))

/-- The drop leaves the engine on the ordinary locking script
with both the witness program and Taproot context absent. -/
theorem Dropped.plain
    (req : Dropped protect (beforeDrop s.mem old vm main ra) (dropBase old) g t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (regions : DropLive live protect old vm main) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) : Plain t.mem vm 1 := by
  simp (disch := decide) only [Plain, req.original h regions clear frame, completed,
    txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel,
    mainModel, stackStores, scriptsModel, assigned, ite_true, eq_self, fields,
    DisjointRead.read_field, Scan.read_eight]
  simp [readLE]

/-- The first item remains the nil slice and the header retains
depth one after Step increments the opcode index and drops the
alternate stack. -/
theorem Dropped.zero
    (req : Dropped protect (beforeDrop s.mem old vm main ra) (dropBase old) g t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (regions : DropLive live protect old vm main) (clear : Clear old vm 440)
    (item : Clear old main 24) (frame : DispatchStack p live old vm main) :
    SliceAt t.mem (vm + 288) main 1 1003 ∧ SliceAt t.mem main 0 0 0 := by
  have apart := itemEngine h
  have fields := zeroReturn_fields (dispatchEmpty h clear ra 0) frame.engine apart
    (btcdRV64ExecuteOpcodeBase + 690) 0
  have head : SliceAt (afterZero s.mem old vm main ra) (vm + 288) main 1 1003 := fields.1
  have elem : SliceAt (afterZero s.mem old vm main ra) main 0 0 0 := fields.2
  constructor
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, req.engine regions clear,
      beforeDrop, DisjointRead.read_field]
    simpa only [SliceAt, BitVec.add_assoc] using head
  have safe := apart.flip.storeField 160 8 (by decide)
  have keep (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE t.mem (main + off) 8 =
        readLE (afterZero s.mem old vm main ra) (main + off) 8 :=
    (req.item regions item fits).trans
      (DisjointRead.read_store (by simpa using safe.field off.toNat 8 fits) _ _)
  simp (disch := decide) only [SliceAt, keep]
  exact elem

/-- The final Step stores change the script index and preserve
the header count and the plain script fields. -/
theorem Plain.finished (h : Plain m vm 1) : Plain (completedStep m vm) vm 2 := by
  obtain ⟨_, count, plain, legacy, tap⟩ := h
  simp (disch := decide) only [Plain, completedStep, finishedScript, resetCounters,
    DisjointRead.read_field, Scan.read_eight]
  exact ⟨trivial, count, plain, legacy, tap⟩

/-- The final Step stores do not change the header of the main
stack. -/
theorem finished_header (head : SliceAt m (vm + 288) main 1 1003) :
    SliceAt (completedStep m vm) (vm + 288) main 1 1003 := by
  simp (disch := decide) only [SliceAt, completedStep, finishedScript, resetCounters,
    BitVec.add_assoc, DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc] using head

end BtcLean.Impl.ISA.RV64.Execute
