import BtcLean.Impl.ISA.RV64.VerifyNumeric
import BtcLean.Impl.ISA.RV64.EvalPositiveNops
import BtcLean.Impl.ISA.Spend.Nops

/-!
  # The first live stack element from an RV64 unlocking script

  The actual first interpreter receives the input script, its own
  execution record and the initially empty stack. This proof stops
  just before the verifier decides whether to save a copy for P2SH.

  Checked claims:
  * Two fills and the two reached allocation requests give a successful
    return at the first interpreter's link with one encoded number.
  * The stack contents agree with base evaluation after 0 through 201
    OP_NOPs followed by OP_1 through OP_16.
  * The original witness selection, live arguments, unused copy, caller
    saves and protected reads survive the interpreter.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Allocations Success Both)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh : Word} {count n : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t : State}

/-- The interpreter has returned a true result and the first main
stack holds the same single item as the independent evaluator.
The second vector has not been initialized with a copy yet. -/
def Unlocked (live : Word → Prop) (bias sp low guard canary : Word)
    (r : Nat → Word) (m : Memory) (bytes : List UInt8) (buf fresh : Word) (t : State) : Prop :=
  t.pc = bias + coreRV64VerifyScriptBase + 224 ∧ t.regs 10 = 1 ∧
  t.regs 26 = sp + 56 ∧ t.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
  Live r sp guard t.regs ∧ EmptyCopy t.mem sp ∧ Saved t.mem sp canary r ∧
  Output.Header t.mem (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
  (∃ item, (∀ flags checker, Script.eval flags .base checker 0 bytes [] = .ok [item]) ∧
    Output.Holds t.mem fresh buf (buf + 1) item) ∧
  (∀ a k, Protected live sp low (r 15) a k → readLE t.mem a k = readLE m a k)

/-- The runtime supplies fresh storage on the two allocation
requests from the reached scriptSig interpreter call. -/
def UnlockHeap (p : Permissions) (live : Word → Prop) (fn : Word)
    (response : State → Option State) (bias sp low guard : Word) (r : Nat → Word)
    (m : Memory) : Prop :=
  ∀ s, Memset.Via p fn response [sp + 217, sp + 258]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s →
    EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s →
    Allocations p live response (bias + coreRV64EvalScriptBase) low s

/-- The first numeric return leaves the actual input value in
the main vector, with the verifier ready for the P2SH decision. -/
theorem unlocked_numeric
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (frame : Span live sp 720) (top : child sp = low + 144)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s)
    (ptr : s.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12))
    (intact : Intact r sp canary m s.mem)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t) :
    Unlocked live bias sp low guard canary r m
      (List.replicate count 97 ++ [op]) buf fresh t := by
  have ⟨_, ret, dst, _, _, _, _, record, err, vector, liveRegs⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inl record, err⟩
  obtain ⟨keep, vectors, saved⟩ := intact
  obtain ⟨pc, restored, yes, _, _, header, holds, effects⟩ := done
  obtain ⟨_, copy, saves⟩ := frameAfterCall (t := t) (env.after keep) call fields top frame
    effects vectors.2.2.2 saved
  obtain ⟨_, top', gp, tp, s0, s1, s2, s3, s4, _, _, s7, s8, _, s10, _⟩ := restored
  rw [dst] at header
  refine ⟨pc.trans ret, yes, s10.trans vector, s2.trans ptr, ?_, copy, saves, header,
    ⟨_, fun flags checker => Spend.eval_positiveNops flags checker limit pos bound opcode,
      holds⟩, ?_⟩
  · simpa only [Live, top', gp, tp, s0, s1, s3, s4, s7, s8] using liveRegs
  intro a k safe
  rw [← keep a k safe.2.2]
  apply Eq.trans _ (Eval.result_read _ (fields.outside safe.2.2))
  apply effects _ _ safe.1 safe.2.1 safe.2.2.2.1
  rw [dst]
  exact safe.2.2.1.storeField 56 24 (by decide)

/-- With SIGPUSHONLY off and up to 201 OP_NOPs before a positive
small integer, the linked verifier reaches the first interpreter
return with the supplied input's encoded number on the stack. -/
theorem unlock_numeric {input : TxIn}
    (sig : input.scriptSig.code.val = List.replicate count 97 ++ [op])
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 10)
      data stop input.scriptSig.code.val)
    (apart : DisjointRead (child sp + -112) 112 (r 10) 32)
    (readable : Span p.readable data (count + 1))
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (frame : Span live sp 720)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (heap : UnlockHeap p live fn response bias sp low guard r m) :
    ∃ s t buf fresh,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      Unlocked live bias sp low guard canary r m input.scriptSig.code.val buf fresh t := by
  rw [sig] at unlock ⊢
  obtain ⟨s, path, call, ptr, intact⟩ :=
    reachSigWithWitness loaded frames env runtime ready stack off
  have ⟨target, _, _, object, _, _, _, record, err, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inl record, err⟩
  have prog := unlock.programAt loaded frames env call (by decide) fields intact.1
  have helpers := num.positiveAt env call fields intact
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have run := Eval.Numeric.returns_positiveNops prog (object.symm ▸ apart)
    readable read limit pos bound opcode helpers (by rw [entry]; exact heap s path call)
  rw [entry] at run
  obtain ⟨before, t, buf, fresh, body, _, step, done⟩ := run
  exact ⟨s, t, buf, fresh, path, call, body.append (.single step), done,
    unlocked_numeric limit pos bound opcode env frame helpers.number.stack call ptr intact done⟩

end BtcLean.Impl.ISA.RV64.Verify
