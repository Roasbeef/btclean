import BtcLean.Impl.ISA.X86.VerifyPairStart
import BtcLean.Impl.ISA.X86.VerifyPairFinish

/-!
  # Two nonempty data pushes in the linked x86-64 verifier

  An empty unlocking script leaves both stacks empty. The locking
  script contains two direct or prefixed pushes of 1 to 520 bytes.
  SIGPUSHONLY, MINIMALDATA and CLEANSTACK are off. The heap contract
  covers the allocations, copies and sized deletes on this path.

  Checked claims:
  * The checked verifier returns the selected input's scriptCheck.
  * False top data takes precedence over an unexpected witness.
  * The caller sees the optional status after the stack is destroyed.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Effects)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
  {token : Script.Token} {tail : List UInt8}
  {ptr move a base dest array address : Word} {bytes payload rest : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

variable {next : UInt8} {item : Script.Token}

/-- The runtime covers the actual locking interpreter call and
the three deletes reached after its checked return. -/
def PairRuntime (p : Permissions) (live remaining : Word → Prop) (response : State → Option State)
    (bias move sp low fs canary data stop : Word) (r : Nat → Word) (f : Flags)
    (m : Memory) (len : Nat) (token item : Script.Token) (rest : List UInt8) : Prop :=
  let base := bias + coreAMD64VerifyScriptBase
  ∀ s, CheckedTrace p ⟨base, r, f, m, fs⟩ s → EvalCall base sp fs r 523 (r 6) 2304 s →
    PairHeap p live response bias move sp low fs (r 9) canary data stop len token item rest s ∧
    ∀ ptr dest array address t start,
      PairPushed p live response bias move sp low fs (r 9)
        ptr dest array address token.data item.data s t →
      CheckedTrace p t start → start.pc = base + 750 →
      PairReleases p remaining response base sp array ptr address
        token.data.length item.data.length start

/-- For the selected input with an empty unlocking script and two
nonempty locking pushes, the verifier returns scriptCheck after
freeing both payloads and the 48-byte array. It reports status 2
for a false second payload, 42 for an unexpected witness on a
true second payload and 0 for success when a status was requested. -/
theorem returns_pair {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (readNext : Script.Token.read next rest = some (item, []))
    (positive : 0 < item.data.length) (limit : item.data.length ≤ 520)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 9) (r 7))
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: tail))
    (span : Span live data (op :: tail).length)
    (gap : DisjointRead low 136 data (op :: tail).length)
    (read : UserSpan p.readable data (op :: tail).length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (copy : Eval.Copy.Resources p live m (bias + coreAMD64EvalScriptBase + 1094) sp low
      (sp + 1984) fs canary)
    (image : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size)
    (suffix : Suffix p live remaining m bias sp low fs r flags (tx.inputWitness i))
    (lib : PushLibrary p live response bias move sp low (r 9) m token.data.length)
    (heap : PairRuntime p live remaining response bias move sp low fs canary data stop r f m
      (op :: tail).length token item (next :: rest)) :
    let ok := Script.scriptCheck flags coins i tx
    ∃ s t u ptr dest array address,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      PairPushed p live response bias move sp low fs (r 9)
        ptr dest array address token.data item.data s t ∧
      CheckedTrace p t u ∧
      ThroughPair p remaining response (bias + coreAMD64VerifyScriptBase) sp array ptr address
        token.data.length item.data.length u
        (Returned r remaining m sp low fs ret ok
          (pushStatus (Script.castToBool item.data) ok)) := by
  have small := pairLength parse bound readNext limit
  have seq := Spend.PushSequence.cons parse pos bound
    (Spend.PushSequence.cons readNext positive limit .nil)
  rw [Spend.scriptCheck_pushSequence flags ordered selected spent sig pk seq small (by simp)]
  have legacy (enabled empty : Bool) : (!(enabled && !empty)) = (!enabled || empty) := by
    cases enabled <;> cases empty <;> rfl
  rw [legacy]
  obtain ⟨_, s, path, start⟩ := reachPk (f := f) ctx warm stack off unlock
  obtain ⟨runtime, release⟩ := heap s path start.1
  obtain ⟨ptr, dest, array, address, t, run⟩ :=
    startPair parse pos bound readNext positive limit ctx minimal locking span gap read reader
      copy image suffix lib path start runtime
  have tests := suffix.pairChecks (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
    ctx locking span gap read parse pos small path start run copy.write
  obtain ⟨u, choose, final⟩ :=
    suffix.finishPair (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
      ctx stack link limit copy.depth copy.write path start run tests
      (fun k => release ptr dest array address t k run)
  exact ⟨s, t, u, ptr, dest, array, address, path, run, choose, final⟩

end BtcLean.Impl.ISA.X86.Verify
