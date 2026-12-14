import BtcLean.Impl.ISA.RV64.ExecutePayloadSpend
import BtcLean.Impl.ISA.RV64.EngineWitnessAbsent

/-!
  # A payload with WITNESS enabled and an empty selected witness

  Neither P2SH nor the native witness program recognizer matches a
  script made up of one nonempty push. The witness-aware constructor
  checks the input's witness count and returns a regular engine.

  Checked claims:
  * The checked constructor observes a zero witness count.
  * The checked Execute return agrees with scriptCheck on both
    outcomes of the payload's Boolean test.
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
  {bytes : List UInt8} {i n : Nat}

/-- The constructor sees the selected empty witness and both flags.
The represented scripts, runtime responses and stack separation
provide the subsequent Execute calls with their inputs. -/
def PayloadAbsentEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (pk : List UInt8) (flags : Script.Flags) : Prop :=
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
    Clear old main 24 ∧ PayloadCalls p live respond m old vm main ra (r 27) (invoke s ra)

open BtcLean.Script in
/-- With WITNESS and P2SH enabled and the selected witness and
scriptSig empty, the linked constructor and Execute agree with
scriptCheck for a single payload of one to 520 bytes. -/
theorem returns_payloadAbsent (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {tail : List UInt8} {token : Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (limit : token.data.length ≤ 520)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (empty : (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : PayloadAbsentEntry p live respond m r old ra e (op :: tail) flags) :
    PayloadRun p live respond m r old e.script e.cap ra (scriptCheck flags coins i tx) := by
  obtain ⟨env, observed, clean, pushOnly, minimal, witness, p2sh, stack, room, runtime, apart,
    free, image, first, second, size, support, allocations, helper, src, even, images, code,
    dispatch, table, drop, checks, link, calls⟩ := entry
  have small := Spend.payloadLength parse limit
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (size.symm.trans eq)
    simp [word] at len
    simp only [List.length_cons] at small
    omega
  obtain ⟨plain, absent⟩ := Spend.pushNoTemplates parse pos
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_witnessAbsent (sig := []) env e (.inr nonzero) clean pushOnly plain absent
      stack second.access.guard room runtime apart free image first second size
      (by decide) small support allocations minimal (by rw [witness, on]; decide)
      (by rw [p2sh, hash]; decide) observed helper src even
  obtain ⟨frame, array, item, responses⟩ := calls vm pair main alt s ret
  have push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78 := by
    rw [(Token.read_consumes parse).1]
    obtain ⟨nz, upper⟩ := Spend.pushOpcode parse pos
    have : op.toNat ≠ 0 := fun h => nz (UInt8.toNat_inj.mp h)
    exact ⟨by omega, upper⟩
  obtain ⟨_, _, _, pushed⟩ :=
    firstPush (token := token) (rest := []) ret env images image second code dispatch table
      stack free apart frame array rfl size rfl (by simp) small parse push.1 push.2 limit ra
  have verdict : scriptCheck flags coins i tx = castToBool token.data := by
    rw [Spend.scriptCheck_payload flags ordered selected spent sig pk parse small pos limit]
    simp [empty]
  rw [verdict]
  refine ⟨vm, pair, main, alt, s, ret, ?_⟩
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  exact FirstPush.finish pushed success env images image second clear item free frame drop checks
    link responses (by simp) small parse pos

end BtcLean.Impl.ISA.RV64.Execute
