import BtcLean.Impl.ISA.RV64.ExecutePayloadReturn
import BtcLean.Impl.ISA.RV64.ExecutePushEntry
import BtcLean.Impl.ISA.Spend.Payload

/-!
  # A complete RV64 btcd spend on a single nonempty push

  The selected scriptSig is empty. The locking script is exactly
  one direct or length-prefixed push of one to 520 bytes. The
  constructor parses both scripts and Execute returns the result
  of applying the Script Boolean rule to the full payload.

  Checked claims:
  * The independent reader supplies the push range, script length
    bound and exclusion of P2SH and native witness templates.
  * The checked public return agrees with scriptCheck, including
    both zero encodings and an earlier nonzero sign byte.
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

/-- The linked constructor returns an engine. Execute on that
engine returns the verdict read from its checked error interface. -/
def PayloadRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old script cap ra : Word) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s, Returned p live respond old vm pair main alt r m script 0 cap s ∧
    PayloadReturn p live respond m old vm ra (r 27) (invoke s ra) verdict

open BtcLean.Script in
/-- With an empty unlocking script and a single nonempty payload,
NewEngine and Execute agree with scriptCheck. The machine runs
without CLEANSTACK, SIGPUSHONLY, MINIMALDATA or WITNESS. Witness
checks in the specification require an empty selected witness. -/
theorem returns_payload (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {tail : List UInt8} {token : Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (limit : token.data.length ≤ 520)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (env : Setup p live old m)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (pushOnly : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (stack : r 2 = old + 200)
    (runtime : Objects p live respond old r m)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (free : StackClear live old)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) e.script e.cap [])
    (second : ParseInput p live m old (r 27) (r 10) (r 12) (op :: tail))
    (size : r 11 = word (op :: tail).length)
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0)
    (src : Transaction p live old (r 13)) (even : r 1 &&& ~~~1 = r 1)
    (images : Images p live old m)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (outside : ∀ vm pair main alt s,
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
      DispatchStack p live old vm main ∧ DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
        Clear old main 24)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (ra : Word) (link : ra &&& ~~~1 = ra)
    (calls : ∀ vm pair main alt s,
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
      PayloadCalls p live respond m old vm main ra (r 27) (invoke s ra)) :
    PayloadRun p live respond m r old e.script e.cap ra (scriptCheck flags coins i tx) := by
  have small := Spend.payloadLength parse limit
  have push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78 := by
    rw [(Token.read_consumes parse).1]
    obtain ⟨nz, upper⟩ := Spend.pushOpcode parse pos
    have : op.toNat ≠ 0 := fun h => nz (UInt8.toNat_inj.mp h)
    exact ⟨by omega, upper⟩
  obtain ⟨_, vm, pair, main, alt, s, ret, _, _, pushed⟩ :=
    newEngineFirstPush (sig := []) (pk := op :: tail) (bytes := op :: tail)
      (token := token) (rest := []) env e clean pushOnly (.inr (Spend.pushNoTemplates parse pos).1)
      stack runtime apart free image first second size (by decide) small support allocations
      minimal witness src even images code dispatch table
      (fun a b c d t h => ⟨(outside a b c d t h).1, (outside a b c d t h).2.1⟩)
      ra rfl (by simp) parse push.1 push.2 limit
  have verdict : scriptCheck flags coins i tx = castToBool token.data := by
    rw [Spend.scriptCheck_payload flags ordered selected spent sig pk parse small pos limit]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  rw [verdict]
  refine ⟨vm, pair, main, alt, s, ret, ?_⟩
  have clear := (objectsClear ret apart).1
  obtain ⟨frame, _, item⟩ := outside vm pair main alt s ret
  have responses := calls vm pair main alt s ret
  obtain ⟨_, _, _, _, success⟩ := ret
  exact FirstPush.finish pushed success env images image second clear item free frame drop checks
    link responses (by simp) small parse pos

end BtcLean.Impl.ISA.RV64.Execute
