import BtcLean.Impl.ISA.RV64.VerifySavedNops

/-!
  # RV64 P2SH copy through the locking interpreter return

  Checked claims:
  * The verifier evaluates the numeric scriptSig, saves a distinct
    stack and evaluates the locking script on the original stack.
  * The second interpreter returns success and both stacks contain
    the same number as in the independent scriptSig evaluation.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (owned own Success Both ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh dst ptr a : Word} {count n k : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t u : State}



/-- With P2SH enabled, a numeric input followed by a locking script
of one through 201 OP_NOPs leaves the original and saved numbers
intact at the second successful interpreter return. -/
theorem returnSavedNumber {input : TxIn} {remaining : Word → Prop}
    {pk finish : Word} {k : Nat}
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
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (h : Legacy p live remaining m bias sp low guard r)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11)
      pk finish (List.replicate (k + 1) 97))
    (size : k < 201) (canRead : Span p.readable pk (k + 1))
    (object : Protected live sp low (r 15) (r 11) 32)
    (script : Protected live sp low (r 15) pk (k + 1))
    (reader : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (table : Protected live sp low (r 15)
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (onFlag : r 13 &&& 1 = 1)
    (heap : UnlockHeap p live fn response bias sp low guard r m)
    (copy : CopyVectorRuntime p live response bias fn sp low r m)
    (payload : CopyByteRuntime p live response bias fn sp low r m) :
    ∃ s t u v w z buf fresh dst ptr,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      Unlocked live bias sp low guard canary r m input.scriptSig.code.val buf fresh t ∧
      ViaNew p (betweenCalls (sourceLive live buf fresh) sp) response
        (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 748)
        sp 24 dst t u ∧ StackMove.Allocation (sourceLive live buf fresh) p dst ∧
      ViaNew p (betweenCalls (vectorLive live buf fresh dst) sp) response
        (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 772)
        sp 1 ptr u v ∧ Number.Allocation (vectorLive live buf fresh dst) p ptr ∧
      Memset.Via p fn response [sp + 345, sp + 386] v w ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 w ∧
      CheckedTrace p w z ∧ z.pc = bias + coreRV64VerifyScriptBase + 328 ∧
      z.regs 10 = 1 ∧ z.regs 26 = sp + 56 ∧
      z.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      Live r sp guard z.regs ∧ readLE z.mem (sp + 8) 8 = 1 ∧ Saved z.mem sp canary r ∧
      SavedNumber sp buf fresh dst ptr n z.mem ∧
      (∀ flags checker, Script.eval flags .base checker 0 input.scriptSig.code.val [] =
        .ok [Script.ScriptNum.encode n]) ∧
      ∀ a len, Protected live sp low (r 15) a len → readLE z.mem a len = readLE m a len := by
  have frame := h.frame.mono h.subset
  have body : Span live (bias + coreRV64VerifyScriptBase) verdictCode.size := by
    simpa using (h.verifier.mono h.subset).field 0 verdictCode.size (by decide)
  obtain ⟨s, t, u, v, buf, fresh, dst, ptr, path, first, run, done, start, vector, vec,
      copied, alloc, resume⟩ :=
    saveNumber sig limit pos bound opcode loaded frames env runtime ready stack off
      unlock apart readable read frame num body onFlag heap copy payload
  have ⟨_, _, _, byte, item, _⟩ := done
  obtain ⟨bodyText, stub⟩ := h.prefix (loaded.context frames) num.number.write
  obtain ⟨w, fills, call, chosen, bit, saved, both, keep⟩ :=
    passSavedNumber num frame pos bound (loaded.context frames) bodyText stub h.slot runtime
      byte item vec alloc resume
  obtain ⟨z, trace, pc, yes, main, key, args, flag, stable, result, reads⟩ :=
    evaluateSavedNops pos bound loaded frames env locking size canRead object script reader table
      read num h call bit saved byte item vec alloc both keep
  refine ⟨s, t, u, v, w, z, buf, fresh, dst, ptr, path, first, run, done, start, vector, vec,
    copied, alloc, fills, call, trace, pc, yes, main, key.trans chosen, args, flag, stable,
    result, ?_, reads⟩
  intro flags checker
  rw [sig]
  exact Spend.eval_positiveNops flags checker limit pos bound opcode

end BtcLean.Impl.ISA.RV64.Verify
