import BtcLean.Impl.ISA.RV64.VerifyNumberSuffix
import BtcLean.Impl.ISA.RV64.EvalNumberOverLimit
import BtcLean.Impl.ISA.RV64.VerifyOverItem
import BtcLean.Impl.ISA.Spend.ZeroNops

/-!
  # Core RV64 rejection of a small positive number and 202 NOPs

  After the interpreter counts the final NOP, the verifier skips its
  truth and template tests. Cleanup releases the encoded byte and the
  stack element using their original pointers and capacities.

  Checked claims:
  * The linked verifier rejects the selected input and reports six
    through any supplied status word, with SIGPUSHONLY off.
  * The independent Script check rejects for any flags and witness.
  * Four zero fills, two allocations and two matching releases
    suffice for the checked path through the verifier's return.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Eval.Numeric (Both owned retained retainedSpan)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop : Word} {n : Nat} {op : UInt8}
  {live remaining : Word → Prop} {response : State → Option State}

/-- When the selected input has an empty scriptSig and its coin
has OP_1 through OP_16 followed by exactly 202 NOPs, the verifier
releases both allocations and returns the Script rejection with
optional status six. -/
theorem returns_numberOverLimit (flags : BtcLean.Script.Flags) {coins : List Coin}
    {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate 202 97)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: List.replicate 202 97))
    (reach : DisjointRead low 144 (r 11) 32)
    (keep : DisjointRead low 144 data 203)
    (readable : Span p.readable data 203)
    (object : Span live (r 11) 32) (script : Span live data 203)
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (table : Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (safeTable : DisjointRead low 144 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (status : r 15 ≠ 0 → DisjointRead low 144 (r 15) 4)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (subset : ∀ a, remaining a → live a)
    (verifier : Span remaining (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (release : LoadedText p remaining m sp (r 15) (bias + coreRV64SizedDeleteBase)
      coreRV64SizedDelete)
    (key : Span remaining guard 8)
    (frame : Span remaining sp 720 ∧ (r 15 ≠ 0 → Span remaining (r 15) 4))
    (heap : PositiveHeap p live remaining fn response bias sp low guard r m) :
    ∃ s t buf fresh,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
      Eval.OverItem (retained live low) s.regs s.mem (child sp) fresh buf (buf + 1) t ∧
      ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 t
        (Returned r remaining m sp low (BtcLean.Script.scriptCheck flags coins i tx) 6) := by
  rw [Spend.scriptCheck_numberOverLimit flags ordered selected spent sig pk pos bound opcode]
  obtain ⟨s, path, call, _, _, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have prog := locking.program loaded frames env call intact.1
  have helpers := num.positive env call intact
  have extra := numberSuffixInputs (frame.1.mono subset) locking num table safeTable reader
    object reach
    (by simpa using script) (by simpa using keep) (by simpa using readable) read call helpers
  rw [List.length_cons, List.length_replicate] at extra
  have separate : s.regs 16 ≠ 0 → DisjointRead low 144 (s.regs 16) 4 := by
    obtain ⟨_, _, _, _, _, _, _, _, err, _⟩ := call
    rw [err]
    exact status
  obtain ⟨alloc, free⟩ := heap s path call
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have result := Eval.Numeric.returns_numberOverLimit prog pos bound opcode helpers extra
    separate (by rw [entry]; exact alloc)
  rw [entry] at result
  obtain ⟨before, t, buf, fresh, body, _, step, byte, element, done⟩ := result
  have run := body.append (.single step)
  have effects := done.2.2.2.2.2.2
  have top : child sp = low + 144 := helpers.number.stack
  have below {a : Word} {k : Nat} (gap : DisjointRead low 144 a k) :
      DisjointRead (child sp + -112) 112 a k := by
    rw [Eval.Numeric.readerBase top]
    exact gap.storeField 32 112 (by decide)
  have span := retainedSpan (frame.1.mono subset) (scratchApart top)
  obtain ⟨keep, headers, saved⟩ := intact
  have cur := env.after keep
  obtain ⟨copy, restored⟩ :=
    frameAfterItem cur call span effects headers.2.2.2 saved
  obtain ⟨text, _⟩ := loaded.templates keep
  obtain ⟨truth, test, reserve⟩ := truthPrefix text (verifier.mono subset)
  obtain ⟨code, exec, codeSpan⟩ := returnPrefix text verifier
  rw [← releaseLocation] at release
  have image := keep.mapped release.2.2.1 release.1
  have apart := num.number.key.2.2.2.1
  have guardWord := readAfterItem call effects (retainedSpan (key.mono subset) apart)
    (below apart) env.value.2.2
  have cleanup : Cleanup p remaining (bias + coreRV64VerifyScriptBase) sp guard canary r t.mem :=
    ⟨⟨run.mapped code exec (codeSpan.mono subset), exec, codeSpan⟩,
      ⟨run.mapped image release.2.1 (release.2.2.2.mono subset), release.2.1, release.2.2.2⟩,
      ⟨frames.1, frame.1⟩, frames.2.2.1, ⟨stack, link⟩, restored,
      cur.value.1, key, guardWord.trans cur.value.2.1⟩
  have releases : ∀ start, CheckedTrace p t start →
      start.pc = bias + coreRV64VerifyScriptBase + 380 →
      Releases p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 start :=
    fun start trace dest => free buf fresh start (run.append trace) byte element dest
  obtain ⟨start, mid, back, rest, dest, payload, drop, last, out, tail, ret, final, addr,
      saved, no, status, kept⟩ :=
    finishOverItem (buf := buf) (cap := 1) call element done (run.mapped truth test reserve)
      test cleanup copy frame.2 releases
  refine ⟨s, t, buf, fresh, path, run, byte, element, done, start, mid, back, rest, dest, payload,
    drop, last, out, tail, ret, final, addr, saved, no, status, ?_⟩
  intro a k safe
  have prior := readAfterItem call effects (retainedSpan (safe.1.mono subset) safe.2.1)
    (below safe.2.1) safe.2.2
  exact (kept.read safe.1).trans (prior.trans (keep _ _ safe.2.2))

end BtcLean.Impl.ISA.RV64.Verify
