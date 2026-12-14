import BtcLean.Impl.ISA.RV64.ExecutePostDrop

/-!
  # The RV64 engine between consecutive opcodes

  The opcode index store after OP_0 is shared by the terminal and
  continuing paths. Only the former calls DropN at this point.

  Checked claims:
  * The script index is one with two scripts, no P2SH or witness
    processing and no active Taproot or conditional execution.
  * The opcode index is one, the operation count zero, and the
    nil main stack item, caller slots and live inputs remain.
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

/-- Step retains exactly one operand with the specified slice header,
the saved calls and the plain engine fields. The operation count and
opcode index are tracked separately. -/
def SingletonData (live : Word → Prop) (m : Memory) (old vm main ra buf len capacity : Word)
    (heap : Memory) : Prop :=
  SavedCalls heap (base old) vm ra ∧ Plain heap vm 1 ∧
  SliceAt heap (vm + 288) main 1 1003 ∧ SliceAt heap main buf len capacity ∧
  readLE heap (vm + 328) 8 = 0 ∧ readLE heap (vm + 360) 8 = 0 ∧
  readLE heap (vm + 312) 1 = 0 ∧ Preserved live old 296 m heap

/-- The nil operand produced by OP_0 specializes the singleton header
to a null pointer, zero length and zero capacity. -/
def StepData (live : Word → Prop) (m : Memory) (old vm main ra : Word) (heap : Memory) : Prop :=
  SingletonData live m old vm main ra 0 0 0 heap

/-- A field outside the tokenizer, operand stack depth and opcode
index still has the value written by the constructor. -/
theorem repeat_original
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : DispatchStack p live old vm main)
    (ra : Word) {off : Word} {n : Nat}
    (fits : off.toNat + n ≤ 440)
    (index : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat)
    (depth : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
    (token : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
    readLE (beforeDrop s.mem old vm main ra) (vm + off) n =
      readLE (completed m vm pair script 0 cap r main alt) (vm + off) n := by
  obtain ⟨stack, slot⟩ := separate (clear.field fits)
  exact ((DisjointRead.atOffsets vm index).read_store
    _ _).trans ((afterZero_engine h clear frame fits depth ra).trans
      ((afterNext_read slot (DisjointRead.atOffsets vm token) _ _).trans
        ((prefix_framed _ _ _ _ _ _ stack).trans ((returnedFrame h).bytes.read off n fits))))

/-- The current ordinary locking script and the empty alternate
and conditional stacks survive the push. The repeated Step starts
at opcode index one without a counted operation. -/
theorem repeat_fields (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : DispatchStack p live old vm main) (ra : Word) :
    let out := beforeDrop s.mem old vm main ra
    Plain out vm 1 ∧ readLE out (vm + 328) 8 = 0 ∧ readLE out (vm + 360) 8 = 0 ∧
    readLE out (vm + 312) 1 = 0 ∧ readLE out (vm + 376) 8 = 0 ∧
    readLE out (vm + 160) 8 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Scan.read_eight ..⟩
  all_goals
    simp (disch := decide) only [Plain, repeat_original h clear frame ra, completed,
      txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel,
      mainModel, stackStores, scriptsModel, assigned, ite_true, eq_self, fields,
      DisjointRead.read_field, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Scan.read_eight]
    try simp [readLE]

/-- The first empty stack item, depth one and saved callers survive
the opcode index increment and the live ranges remain intact. -/
theorem repeat_data (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (item : Clear old main 24)
    (frame : DispatchStack p live old vm main) (free : StackClear live old) (ra : Word) :
    StepData live m old vm main ra (beforeDrop s.mem old vm main ra) := by
  have apart := itemEngine h
  have fields := zeroReturn_fields (dispatchEmpty h clear ra 0) frame.engine apart
    (btcdRV64ExecuteOpcodeBase + 690) 0
  have head : SliceAt (afterZero s.mem old vm main ra) (vm + 288) main 1 1003 := fields.1
  have elem : SliceAt (afterZero s.mem old vm main ra) main 0 0 0 := fields.2
  obtain ⟨plain, empty, depth, minimal, _⟩ := repeat_fields h clear frame ra
  refine ⟨beforeDrop_saved clear item _ _, plain, ?_, ?_, empty, depth, minimal,
    beforeDrop_kept h free frame ra⟩
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, beforeDrop, DisjointRead.read_field]
    simpa only [SliceAt, BitVec.add_assoc] using head
  have safe := apart.flip.storeField 160 8 (by decide)
  have keep (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (beforeDrop s.mem old vm main ra) (main + off) 8 =
        readLE (afterZero s.mem old vm main ra) (main + off) 8 :=
    DisjointRead.read_store (by simpa using safe.field off.toNat 8 fits) _ _
  simp (disch := decide) only [SliceAt, keep]
  exact elem

end BtcLean.Impl.ISA.RV64.Execute
