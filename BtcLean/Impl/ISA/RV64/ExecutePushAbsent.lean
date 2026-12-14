import BtcLean.Impl.ISA.RV64.ExecutePushSpend
import BtcLean.Impl.ISA.RV64.EngineWitnessAbsent

/-!
  # RV64 push sequences with WITNESS enabled and an empty witness.

  The locking script begins with a nonempty data push, so the
  witness helper finds no program. The selected witness count
  is zero and execution continues on the returned engine.

  Checked claims:
  * With WITNESS and P2SH enabled, the linked constructor
    returns an engine on the nonmatching script.
  * Execute returns the independent push-sequence verdict.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
variable {out : Memory} {pk : List UInt8}

/-- The constructor reads the selected zero witness count and matching
WITNESS and P2SH bits. All occupied headers are live across DropN. -/
def PushSequenceAbsentEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (pk : List UInt8) (depth : Nat) (flags : Script.Flags) : Prop :=
  Setup p live old m ∧ e.WitnessFields live 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 4096 = (if flags.witness then 4096 else 0) ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 1 = (if flags.p2sh then 1 else 0) ∧
  r 2 = old + 200 ∧ (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat ∧
  Objects p live respond old r m ∧
  (∀ vm pair t, ViaPair p live respond old vm pair r m t →
    Clear old vm 440 ∧ Clear old pair 48) ∧
  StackClear live old ∧ ParserImage p live m old (r 27) ∧
  ParseInput p live m old (r 27) e.script e.cap [] ∧
  ParseInput p live m old (r 27) (r 10) (r 12) pk ∧
  r 11 = word pk.length ∧
  StackSetup p live old m ∧ StackAllocations p live respond old r m ∧
  BuildWitness.CheckImage p live m old ∧ Transaction p live old (r 13) ∧
  r 1 &&& ~~~1 = r 1 ∧ Images p live old m ∧
  Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
    (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) ∧
  Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
    (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) ∧
  Span p.readable btcdRV64OpcodesBase (256 * 32) ∧
  DropImages p live old m ∧ CheckImages p live old m ∧ ra &&& ~~~1 = ra ∧
  ∀ vm pair main alt s, Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
    DispatchStack p live old vm main ∧ DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
    PushSequenceCalls p live respond m old vm main ra (r 27) (invoke s ra) depth

open BtcLean.Script in
/-- With WITNESS and P2SH on, an empty selected witness and
scriptSig give the same verdict for a nonempty locking sequence
of data pushes in the linked execution and scriptCheck. -/
theorem returns_pushSequenceAbsent (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (nonempty : 0 < bytes.length)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (empty : (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : PushSequenceAbsentEntry p live respond m r old ra e bytes tokens.length flags) :
    PushSequenceRun p live respond m r old e.script e.cap ra tokens.length
      (scriptCheck flags coins i tx) := by
  obtain ⟨env, observed, clean, pushOnly, minimal, witness, p2sh, stack, room, runtime, apart,
    free, image, first, second, length, support, allocations, helper, src, even, images, code,
    dispatch, table, drop, checks, link, calls⟩ := entry
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at len
    omega
  obtain ⟨plain, absent⟩ := seq.noTemplates
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_witnessAbsent (sig := []) env e (.inr nonzero) clean pushOnly plain absent
      stack second.access.guard room runtime apart free image first second length
      (by decide) size support allocations minimal (by rw [witness, on]; decide)
      (by rw [p2sh, hash]; decide) observed helper src even
  obtain ⟨frame, array, responses⟩ := calls vm pair main alt s ret
  have verdict : scriptCheck flags coins i tx = Spend.pushTruth tokens := by
    rw [Spend.scriptCheck_pushSequence flags ordered selected spent sig pk seq size depth]
    simp [empty]
  rw [verdict]
  exact ⟨vm, pair, main, alt, s, ret,
    executePushVerdict ret env images image second code dispatch table stack free apart frame
      array length nonempty size seq depth drop checks clean link responses⟩

end BtcLean.Impl.ISA.RV64.Execute
