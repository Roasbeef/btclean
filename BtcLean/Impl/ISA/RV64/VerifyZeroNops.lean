import BtcLean.Impl.ISA.RV64.VerifyZeroSpend
import BtcLean.Impl.ISA.RV64.VerifyZeroSuffix
import BtcLean.Impl.ISA.RV64.EvalCopyNops
import BtcLean.Impl.ISA.Spend.ZeroNops

/-!
  # The RV64 VerifyScript return for OP_0 and one through 201 NOPs

  Both base interpreter calls succeed. The NOP suffix leaves the
  initial empty element in place, so the verifier rejects at its
  truth check. The machine path has SIGPUSHONLY and MINIMALDATA off.
  The independent Script verdict holds for all flags and witnesses.

  Checked claims:
  * Four zero fills, one allocation of 24 bytes and one sized release
    suffice, including for a locking script of length 23.
  * The linked verifier restores its caller and returns the selected
    input's false verdict, with status two when requested.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Eval.Copy (ViaCopy Success)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp fn guard canary data stop : Word} {live remaining : Word → Prop}
  {response : State → Option State} {n : Nat}

/-- With an empty unlocking script and a coin locked by OP_0 followed
by one through 201 NOPs, the linked verifier returns false and agrees
with scriptCheck. It restores the caller, preserves disjoint live
reads and writes status two when requested. -/
theorem returns_zeroNops (flags : BtcLean.Script.Flags) {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat} (positive : 0 < n) (bound : n ≤ 201)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate n 97)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (off : r 13 &&& 32 = 0) (minimal : r 13 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (0 :: List.replicate n 97))
    (constants : CountData p m (bias + coreRV64EvalScriptBase) sp (r 15))
    (table : Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (object : Span live (r 11) 32) (apart : DisjointRead (child sp + -112) 112 (r 11) 32)
    (script : Span live data (n + 1)) (readable : Span p.readable data (n + 1))
    (zero : Zero p live remaining m bias sp guard canary r)
    (heap : ZeroHeap p live remaining fn response bias sp guard r m) :
    ∃ s t mid back fresh,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      ViaCopy p live response (bias + coreRV64EvalScriptBase) (child sp) fresh s t ∧
      Success p live s.regs s.mem (child sp) fresh t ∧ CheckedTrace p t mid ∧
      ViaDelete p remaining response (bias + coreRV64VerifyScriptBase) sp 472 fresh 24 mid back ∧
      Returns p back (fun out => out.pc = r 1 ∧ GetOp.Restored r out.regs ∧
        out.regs 10 = 0 ∧
        out.regs 10 = (if BtcLean.Script.scriptCheck flags coins i tx then 1 else 0) ∧
        (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 2) ∧
        ∀ a k, Span remaining a k → DisjointRead (child sp + -112) 112 a k →
          Outside sp (r 15) a k → readLE out.mem a k = readLE m a k) := by
  rw [Spend.scriptCheck_zeroNops flags bound ordered selected spent sig pk]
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
  have result := Eval.Copy.returns_zeroNops positive bound prog inputs extra policy
    (by rw [entry]; exact alloc)
  rw [entry] at result
  obtain ⟨before, t, fresh, run, _, step, done⟩ := result
  have via := ViaNew.append run (.single step)
  obtain ⟨mid, back, rest, drop, last, out, tail, ret, final, addr, saved, no, code, keep⟩ :=
    zero.finish loaded frames env stack link heap path call intact via done
  exact ⟨s, t, mid, back, fresh, path, via, done, rest, drop, last, out, tail, ret, final,
    addr, saved, no, no, code, keep⟩

end BtcLean.Impl.ISA.RV64.Verify
