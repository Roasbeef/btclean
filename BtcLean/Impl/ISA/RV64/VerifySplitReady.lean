import BtcLean.Impl.ISA.RV64.VerifySplitPreserve

/-!
  # The inherited RV64 stack and the locking program

  The first EvalScript return supplies both allocations. The second
  execution record resides inside the original caller frame.

  Checked claims:
  * The inherited stack contains the actual first payload.
  * A nonempty locking program starts with the second execution record, the
    original reader and the growth constants.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {s t u : State}
  {bias base move sp low guard canary fn data stop fresh ptr buf array addr : Word}
  {live remaining : Word → Prop} {response : State → Option State} {n : Nat}
  {op : UInt8} {token : Script.Token} {tail bytes : List UInt8}

/-- A live vector and one copied unlocking payload satisfy the
inherited ownership and output conditions of the second interpreter. -/
theorem Pushed.inherited
    (h : Pushed p live response base move sp buf fresh ptr bytes s t)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 u)
    (frame : Span live sp 720) (pos : 0 < bytes.length)
    (header : Output.Header u.mem (sp + 56) fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds u.mem fresh ptr (ptr + word bytes.length) bytes) :
    Eval.Payload.Sequence.Inherited p live u.mem u.regs [(ptr, bytes)] fresh 1 := by
  obtain ⟨_, array, storage, _⟩ := h
  obtain ⟨_, _, dst, _, _, _, _, record, _⟩ := call
  refine ⟨by simp, le_rfl, ?_, ⟨?_, StackItems.Owned.appendWithArray (items := []) .nil
    pos ?_ ?_⟩, ?_, ?_⟩
  · rw [dst]
    exact header
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simpa [word] using item
  · rw [StackItems.withItems_nil]
    exact array
  · rw [StackItems.withItems_nil]
    exact storage
  · rw [record, BitVec.add_assoc]
    exact frame.field 380 4 (by decide)
  · rw [record, BitVec.add_assoc]
    exact frame.field 377 1 (by decide)

/-- Any nonempty locking script within the size limit receives
the original program, reader, growth constants and library
binding for each token of the script. -/
theorem setupLockingScript
    (loaded : Loaded p s.mem bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (minimal : r 13 &&& 64 = 0)
    (locking : Locking p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: tail))
    (readable : Span p.readable data (op :: tail).length)
    (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining s.mem bias sp guard canary r)
    (tables : PairTables p live s.mem bias sp (r 15))
    (library : ∀ token ∈ Script.Token.readAll (op :: tail),
      PairLibrary p live bias move sp (r 15) s.mem token.data.length)
    (small : (op :: tail).length ≤ 10000)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s) :
    Eval.Payload.Sequence.Context p live s.mem s.regs bias move (child sp) guard canary
      data stop (op :: tail) := by
  have same : Preserved sp (r 15) s.mem s.mem := fun _ _ _ => rfl
  have prog := locking.program loaded frames env call same
  have fields : Fields sp (r 15) s.regs :=
    ⟨.inr call.2.2.2.2.2.2.2.1, call.2.2.2.2.2.2.2.2.1⟩
  have inputs := copy.siteAt (s := s) env call.2.2.1 fields same
  have reader := copy.reader (s := s) text script same
  refine ⟨prog, reader, inputs, ?_, tables.after copy call same, readable,
    small, ?_, ?_, ?_⟩
  · rw [(Eval.copyTarget bias).1]
    rw [← (StackCopy.addresses bias).2.1] at maximum
    exact maximum
  · rw [call.2.2.2.2.1, minimal]
  · rw [call.2.2.1]
    exact locking.script.1.storeField 56 24 (by decide)
  · exact fun tok member => (library tok member).after call same

/-- The linked program, allocation resources and library binding
suffice at the second interpreter call with an occupied stack. -/
theorem setupLockingPush
    (loaded : Loaded p s.mem bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (minimal : r 13 &&& 64 = 0)
    (locking : Locking p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: tail))
    (readable : Span p.readable data (op :: tail).length)
    (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining s.mem bias sp guard canary r)
    (tables : PairTables p live s.mem bias sp (r 15))
    (library : PairLibrary p live bias move sp (r 15) s.mem token.data.length)
    (parse : Script.Token.read op tail = some (token, [])) (bound : token.data.length ≤ 520)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s) :
    Eval.Payload.Sequence.Context p live s.mem s.regs bias move (child sp) guard canary
      data stop (op :: tail) := by
  refine setupLockingScript loaded frames env minimal locking readable script text maximum
    copy tables ?_ (Spend.payloadLength parse bound) call
  rw [Script.Token.readAll_of_read_some parse]
  intro tok member
  have : tok = token := by simpa [Script.Token.readAll] using member
  subst tok
  exact library

end BtcLean.Impl.ISA.RV64.Verify
