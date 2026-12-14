import BtcLean.Impl.ISA.RV64.VerifyZeroSpend
import BtcLean.Impl.ISA.RV64.VerifyZeroSuffix
import BtcLean.Impl.ISA.RV64.VerifyOverItem
import BtcLean.Impl.ISA.Spend.ZeroNops

/-!
  # Core RV64 rejection of OP_0 followed by 202 NOPs

  The operation count error occurs before the verifier's truth
  test. The initial OP_0 allocated one stack element. The failure
  path must release that element and retain status six.

  Checked claims:
  * The linked verifier rejects in agreement with scriptCheck for
    the selected input with an empty unlocking script. SIGPUSHONLY
    and MINIMALDATA are off on the machine path.
  * Four zero fills, one allocation of 24 bytes and one matching
    release suffice. The returned status is six when requested.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Eval.Copy (ViaCopy)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp fn guard canary data stop : Word} {live remaining : Word → Prop}
  {response : State → Option State}

/-- With an empty selected scriptSig and OP_0 followed by exactly
202 NOPs, the verifier releases the allocated element and returns
false with optional status six. The independent Script check rejects
for any flags and witness. -/
theorem returns_zeroOverLimit (flags : BtcLean.Script.Flags) {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate 202 97)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (off : r 13 &&& 32 = 0) (minimal : r 13 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (0 :: List.replicate 202 97))
    (constants : CountData p m (bias + coreRV64EvalScriptBase) sp (r 15))
    (table : Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (object : Span live (r 11) 32) (apart : DisjointRead (child sp + -112) 112 (r 11) 32)
    (script : Span live data 203) (readable : Span p.readable data 203)
    (zero : Zero p live remaining m bias sp guard canary r)
    (heap : ZeroHeap p live remaining fn response bias sp guard r m) :
    ∃ s t mid back fresh,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      ViaCopy p live response (bias + coreRV64EvalScriptBase) (child sp) fresh s t ∧
      StackMove.Allocation live p fresh ∧ Eval.OverItem live s.regs s.mem (child sp) fresh 0 0 t ∧
      CheckedTrace p t mid ∧
      ViaDelete p remaining response (bias + coreRV64VerifyScriptBase) sp 472 fresh 24 mid back ∧
      Returns p back (fun out => out.pc = r 1 ∧ GetOp.Restored r out.regs ∧
        out.regs 10 = 0 ∧
        out.regs 10 = (if BtcLean.Script.scriptCheck flags coins i tx then 1 else 0) ∧
        (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 6) ∧
        ∀ a k, Span remaining a k → DisjointRead (child sp + -112) 112 a k →
          Outside sp (r 15) a k → readLE out.mem a k = readLE m a k) := by
  rw [Spend.scriptCheck_zeroOverLimit flags ordered selected spent sig pk]
  obtain ⟨s, path, call, _, _, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have prog := locking.program loaded frames env call intact.1
  have inputs := zero.inputs env call intact
  have extra := zero.suffix frames env locking constants table reader object apart
    (by simpa using script) (by simpa using readable) call intact
  have alloc := (heap s path call).1
  have pc := call.1
  rw [eval_location] at pc
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by
    rw [← pc]
  have policy : s.regs 12 &&& 64 = 0 := by rw [call.2.2.2.2.1, minimal]
  have result := Eval.Copy.returns_zeroOverLimit prog inputs extra policy
    (by rw [entry]; exact alloc)
  rw [entry] at result
  obtain ⟨before, t, fresh, run, _, step, element, done⟩ := result
  have via := ViaNew.append run (.single step)
  have effects := done.2.2.2.2.2.2
  have key := readAfterItem call effects (zero.key.mono zero.subset)
    zero.copy.key.2.2.2.1 env.value.2.2
  obtain ⟨mapped, ex, copy, _, cleanup⟩ :=
    zero.cleanupWith loaded frames env stack link call intact via element effects key
  have releases : ∀ start, CheckedTrace p t start →
      start.pc = bias + coreRV64VerifyScriptBase + 380 →
      Releases p remaining response (bias + coreRV64VerifyScriptBase) sp fresh 0 0 start := by
    intro start prior _
    constructor
    · intro _ ask
      exact (ask.2.2.2.2.2.2 rfl).elim
    intro mid payload dest
    rw [Payload, ite_eq_left rfl] at payload
    exact (heap s path call).2 fresh mid (ViaNew.append via (prior.trans payload)) element dest
  obtain ⟨start, mid, back, rest, _, payload, drop, last, out, tail, ret, final, addr, saved,
    no, code, keep⟩ :=
    finishOverItem (buf := 0) (cap := 0) call element done mapped ex cleanup copy zero.frame.2
      releases
  rw [Payload, ite_eq_left rfl] at payload
  refine ⟨s, t, mid, back, fresh, path, via, element, done, rest.trans payload, drop,
    last, out, tail, ret, final, addr, saved, no, no, code, ?_⟩
  intro a k span below away
  have prior := readAfterItem call effects (span.mono zero.subset) below away
  exact (keep.read span).trans (prior.trans (intact.1 _ _ away))

end BtcLean.Impl.ISA.RV64.Verify
