import BtcLean.Impl.ISA.RV64.VerifyPushEntry
import BtcLean.Impl.ISA.RV64.VerifyNumericUnlock

/-!
  # A nonempty unlocking push on RV64

  The first EvalScript call uses the data record at offset 216
  and returns to offset 224. It publishes a one-slot stack before
  VerifyScript tests the P2SH bit. A false payload also returns
  success here, since truth is tested after the locking script.

  Checked claims:
  * The linked reader, copy and release paths return a stack with
    exactly the payload of the unlocking script.
  * The verifier's saved registers, empty backup vector and protected
    reads survive the interpreter call.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard canary fn move data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {tail : List UInt8} {token : Script.Token}

/-- At the reached first interpreter call, the allocator provides
the reader and stack storage and handles the temporary release. -/
def UnlockPayloadHeap (p : Permissions) (live : Word → Prop) (fn move : Word)
    (response : State → Option State) (bias sp guard : Word) (r : Nat → Word)
    (m : Memory) (n : Nat) : Prop :=
  let eval := bias + coreRV64EvalScriptBase
  let base := bias + coreRV64VerifyScriptBase
  ∀ s, Memset.Via p fn response [sp + 217, sp + 258] ⟨base, r, m⟩ s →
    EvalCall base sp guard r 224 (r 10) 216 s →
    Eval.Payload.Runtime p live response eval (child sp) s ∧
    Eval.Payload.Allocations p live response eval (child sp) n s ∧
    Eval.Payload.Cleanup p live response eval move (child sp) n s

/-- The first interpreter successfully returns to the verifier with
one owned item and an intact caller frame. -/
def UnlockPushed (live : Word → Prop) (bias sp low guard canary : Word)
    (r : Nat → Word) (m : Memory) (bytes : List UInt8) (fresh ptr : Word) (t : State) : Prop :=
  t.pc = bias + coreRV64VerifyScriptBase + 224 ∧ t.regs 10 = 1 ∧
  t.regs 26 = sp + 56 ∧ t.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
  Live r sp guard t.regs ∧ EmptyCopy t.mem sp ∧ Saved t.mem sp canary r ∧
  Output.Header t.mem (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh ptr (ptr + word bytes.length) bytes ∧
  (∀ a k, Protected live sp low (r 15) a k → readLE t.mem a k = readLE m a k)

/-- The verifier can prepare the locking call after any successful
unlocking return that preserved the live caller ranges. -/
def UnlockFrame (live : Word → Prop) (bias sp low guard canary : Word)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = bias + coreRV64VerifyScriptBase + 224 ∧ t.regs 10 = 1 ∧
  t.regs 26 = sp + 56 ∧ t.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
  Live r sp guard t.regs ∧ EmptyCopy t.mem sp ∧ Saved t.mem sp canary r ∧
  (∀ a k, Protected live sp low (r 15) a k → readLE t.mem a k = readLE m a k)

/-- The first interpreter's return restores the verifier's saved
state independently of the number of pushed items. -/
theorem unlockFrame {s t : State}
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (frame : Span live sp 720) (top : child sp = low + 144)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s)
    (witness : s.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12))
    (intact : Intact r sp canary m s.mem)
    (pc : t.pc = s.regs 1) (restored : GetOp.Restored s.regs t.regs) (yes : t.regs 10 = 1)
    (effects : Eval.Numeric.Effects live s.regs low (child sp) s.mem t.mem) :
    UnlockFrame live bias sp low guard canary r m t := by
  have ⟨_, ret, dst, _, _, _, _, record, err, vector, liveRegs⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inl record, err⟩
  obtain ⟨keep, vectors, saved⟩ := intact
  obtain ⟨_, copy, saves⟩ := frameAfterCall (t := t) (env.after keep) call fields top frame
    effects vectors.2.2.2 saved
  obtain ⟨_, top', gp, tp, s0, s1, s2, s3, s4, _, _, s7, s8, _, s10, _⟩ := restored
  refine ⟨pc.trans ret, yes, s10.trans vector, s2.trans witness, ?_, copy, saves, ?_⟩
  · simpa only [Live, top', gp, tp, s0, s1, s3, s4, s7, s8] using liveRegs
  intro a k safe
  rw [← keep a k safe.2.2]
  apply Eq.trans _ (Eval.result_read _ (fields.outside safe.2.2))
  apply effects _ _ safe.1 safe.2.1 safe.2.2.2.1
  rw [dst]
  exact safe.2.2.1.storeField 56 24 (by decide)

/-- After a successful first push, the verifier retains the header,
payload, backup vector, caller saves and protected byte ranges. -/
theorem Pushed.unlock {s t : State} {buf fresh ptr : Word} {bytes : List UInt8}
    (push : Pushed p live response (bias + coreRV64EvalScriptBase) move sp buf fresh ptr bytes s t)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (frame : Span live sp 720) (top : child sp = low + 144)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s)
    (witness : s.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12))
    (intact : Intact r sp canary m s.mem) :
    UnlockPushed live bias sp low guard canary r m bytes fresh ptr t := by
  have effects := push.effects top
  obtain ⟨_, _, _, pc, restored, yes, header, holds, _⟩ := push
  obtain ⟨back, ok, vector, selected, regs, copy, saves, keep⟩ :=
    unlockFrame (t := t) env frame top call witness intact pc restored yes effects
  rw [call.2.2.1] at header
  exact ⟨back, ok, vector, selected, regs, copy, saves, header, holds, keep⟩

/-- A complete push in scriptSig leaves its exact bytes in the
owned main stack. The first two fills precede the linked interpreter
call, and the temporary reader buffer has been released at return. -/
theorem unlock_payload {input : TxIn}
    (sig : input.scriptSig.code.val = op :: tail)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720)
    (off : r 13 &&& 32 = 0) (minimal : r 13 &&& 64 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 10) data stop input.scriptSig.code.val)
    (space : child sp = low + 144)
    (readable : Span p.readable data (op :: tail).length)
    (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (lib : PushLibrary p live response bias move sp (r 15) m token.data.length)
    (heap : UnlockPayloadHeap p live fn move response bias sp guard r m token.data.length) :
    ∃ s t buf fresh ptr,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Pushed p live response (bias + coreRV64EvalScriptBase) move sp buf fresh ptr token.data s t ∧
      UnlockPushed live bias sp low guard canary r m token.data fresh ptr t := by
  rw [sig] at unlock
  have small := Spend.payloadLength parse bound
  obtain ⟨s, path, call, witness, intact⟩ :=
    reachSigWithWitness loaded frames env runtime ready stack off
  have ⟨_, _, dst, _, _, _, _, record, err, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inl record, err⟩
  have prog := unlock.programAt loaded frames env call (by decide) fields intact.1
  have inputs := copy.inputsAt env dst fields intact
  have reader := copy.reader (s := s) text script intact.1
  obtain ⟨first, alloc, cleanup⟩ := heap s path call
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have policy : s.regs 12 &&& 64 = 0 := by rw [call.2.2.2.2.1, minimal]
  have table : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size := by
    rw [(Eval.copyTarget bias).1]
    rw [← (StackCopy.addresses bias).2.1] at maximum
    exact maximum
  have result := Eval.Payload.returns_single prog reader inputs table readable small policy
    parse pos bound (by rw [entry]; exact first) (by rw [entry]; exact alloc)
    (lib.afterAt fields intact.1) (by rw [entry]; exact cleanup)
  rw [entry] at result
  obtain ⟨buf, fresh, ptr, back, calls, element, storage, before, t, tail, ret, step, ok⟩ := result
  have pushed : Pushed p live response (bias + coreRV64EvalScriptBase) move sp
      buf fresh ptr token.data s t := ⟨⟨back, before, calls, tail, ret, step⟩, element, storage, ok⟩
  exact ⟨s, t, buf, fresh, ptr, path, call, pushed,
    pushed.unlock env (copy.frame.1.mono copy.subset) space call witness intact⟩

end BtcLean.Impl.ISA.RV64.Verify
