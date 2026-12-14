import BtcLean.Impl.ISA.X86.ExecutePayloadReturn
import BtcLean.Impl.ISA.X86.ExecutePushEntry
import BtcLean.Impl.ISA.Spend.Payload

/-!
  # The x86-64 btcd spend of a single pushed payload

  The selected input has empty scriptSig. The locking script consists
  of one data push, direct or prefixed, with one to 520 bytes. The
  push excludes P2SH even at a total script length of 23 bytes.

  Checked claims:
  * NewEngine and Execute return the scriptCheck verdict for the same
    selected input and coin, with no unexpected witness.
  * The returned engine starts with four allocations. Execute uses
    one error conversion on success and two on ErrEvalFalse.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs : Word} {f : Flags} {respond : State → Option State}

/-- The linked constructor returns an engine on which the public
Execute call returns the specified verdict through its checked RET. -/
def PayloadRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script cap ra : Word)
    (verdict : Bool) : Prop :=
  ∃ vm pair main alt s,
    Returned p live respond old fs vm pair main alt r f m script 0 cap s ∧
    PayloadReturn p live respond m old fs vm (r 5) ra (r 14) (invoke s ra) verdict

open BtcLean.Script in
/-- With an empty unlocking script and one nonempty push, the linked
constructor and Execute calls agree with scriptCheck. The machine runs
without CLEANSTACK, SIGPUSHONLY, MINIMALDATA or WITNESS. The specification
can enable witness checks when the selected input has no witness. -/
theorem returns_payload (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {tail : List UInt8} {token : Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (limit : token.data.length ≤ 520)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (env : Setup p live old m)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (pushOnly : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (stack : r 4 = old + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (runtime : Objects p live respond old fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      ClearAt true old vm 440 ∧ ClearAt true old pair 48)
    (free : StackClearAt true live old)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) e.script e.cap [])
    (second : ParseInput p live m old (r 14) (r 0) (r 1) (op :: tail))
    (size : r 3 = word (op :: tail).length)
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false)
    (src : Transaction p live old (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (images : Images p live old m) (code : DispatchImages p live old m)
    (outside : ∀ vm pair main alt s,
      Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
      DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (ra : Word) (link : ra.toNat < 2 ^ 47)
    (calls : ∀ vm pair main alt s,
      Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
      PayloadCalls p live respond m old fs vm main (r 5) ra (r 14) (invoke s ra)) :
    PayloadRun p live respond m r f old fs e.script e.cap ra (scriptCheck flags coins i tx) := by
  have small := Spend.payloadLength parse limit
  have push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78 := by
    rw [(Token.read_consumes parse).1]
    obtain ⟨nz, upper⟩ := Spend.pushOpcode parse pos
    refine ⟨?_, upper⟩
    have : op.toNat ≠ 0 := fun h => nz (UInt8.toNat_inj.mp h)
    omega
  obtain ⟨_, vm, pair, main, alt, s, ret, _, _, _, pushed⟩ :=
    newEngineFirstPush (sig := []) (pk := op :: tail) (bytes := op :: tail)
      (token := token) (rest := []) env e clean pushOnly (.inr (Spend.pushNoTemplates parse pos).1)
      stack lo hi runtime apart free image first second size (by decide) small support allocations
      minimal witness src canonical images code outside ra rfl (by simp) parse push limit
  have verdict : scriptCheck flags coins i tx = castToBool token.data := by
    rw [Spend.scriptCheck_payload flags ordered selected spent sig pk parse small pos limit]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  rw [verdict]
  refine ⟨vm, pair, main, alt, s, ret, ?_⟩
  have clear := (objectsClear ret
    (fun a b c via => ⟨(apart a b c via).1.clear, (apart a b c via).2.clear⟩)).1
  have item : DisjointRead main 24 (child old) 440 := by
    simpa using (outside vm pair main alt s ret).storeField 0 24 (by decide)
  have responses := calls vm pair main alt s ret
  obtain ⟨_, _, _, _, success⟩ := ret
  exact FirstPush.finish pushed success env images image second
    (fun a n span gap => (free a n span gap).clear) clear item drop checks link responses
    small pos limit

end BtcLean.Impl.ISA.X86.Execute
