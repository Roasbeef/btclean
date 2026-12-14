import BtcLean.Impl.ISA.X86.ExecutePayloadSpend
import BtcLean.Impl.ISA.X86.EngineWitnessAbsent

/-!
  # A single x86-64 data push with witness checks enabled

  Neither a direct nor a prefixed nonempty push can be P2SH or a
  witness program. With an empty selected witness, the linked witness
  helper returns nil. Execute then receives the constructed engine
  and follows the ordinary push path.

  Checked claims:
  * The constructor reads the empty witness of this selected input.
  * The final Boolean decides between a nil error and ErrEvalFalse.
  * Both returns agree with scriptCheck on the same input and coin.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs ra : Word} {respond : State → Option State} {f : Flags}

/-- The constructor sees an empty selected witness and the same
P2SH and WITNESS bits as scriptCheck. Its returned engine has room
for Execute's frame and the runtime supplies the reached conversions. -/
def PayloadAbsentEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (pk : List UInt8) (flags : Script.Flags) : Prop :=
  Setup p live old m ∧ e.WitnessFields live 0 ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = flags.witness ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = flags.p2sh ∧
  r 4 = old + 200 ∧ r 46 = 0 ∧ r 47 = 0 ∧ (readLE m (r 4) 8).toNat < 2 ^ 47 ∧
  Objects p live respond old fs r f m ∧
  (∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
    ClearAt true old vm 440 ∧ ClearAt true old pair 48) ∧
  StackClearAt true live old ∧ ParserImage p live m old (r 14) ∧
  ParseInput p live m old (r 14) e.script e.cap [] ∧
  ParseInput p live m old (r 14) (r 0) (r 1) pk ∧
  r 3 = word pk.length ∧
  StackSetup p live old m ∧ StackAllocations p live respond old fs r f m ∧
  Loaded live old m btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram
    (UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size) ∧
  Loaded live old m btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram
    (UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size) ∧
  Transaction p live old (r 7) ∧ Images p live old m ∧ DispatchImages p live old m ∧
  DropImages p live old m ∧ CheckImages p live old m ∧ ra.toNat < 2 ^ 47 ∧
  ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
    DisjointRead main (24 * 1003) (child old) 440 ∧
    PayloadCalls p live respond m old fs vm main (r 5) ra (r 14) (invoke s ra)

open BtcLean.Script in
/-- With WITNESS and P2SH enabled and an empty selected witness,
one bounded push in the locking script produces the scriptCheck
verdict via the linked constructor and Execute returns. -/
theorem returns_payloadAbsent (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {tail : List UInt8} {token : Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (limit : token.data.length ≤ 520)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (empty : (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (entry : PayloadAbsentEntry p live respond m r f old fs ra e (op :: tail) flags) :
    PayloadRun p live respond m r f old fs e.script e.cap ra (scriptCheck flags coins i tx) := by
  obtain ⟨env, observed, clean, pushOnly, minimal, witness, p2sh, stack, low, high, canonical,
    runtime, apart, free, image, first, second, size, support, allocations, build, test, src,
    images, code, drop, checks, link, calls⟩ := entry
  have small := Spend.payloadLength parse limit
  have nonzero : r 3 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (size.symm.trans eq)
    simp [word] at len
    simp only [List.length_cons] at small
    omega
  obtain ⟨ordinary, absent⟩ := Spend.pushNoTemplates parse pos
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_witnessAbsent (sig := []) env e observed (.inr nonzero) clean pushOnly minimal
      (witness.trans on) (p2sh.trans hash) ordinary absent stack low high canonical runtime apart
      free image first second size (by decide) small support allocations build test src
  obtain ⟨outside, run⟩ := calls vm pair main alt s constructed
  have clear := (objectsClear constructed
    (fun a b c via => ⟨(apart a b c via).1.clear, (apart a b c via).2.clear⟩)).1
  have safe : StackClear live old := fun a k alive gap => (free a k alive gap).clear
  have push : 1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78 := by
    rw [(Token.read_consumes parse).1]
    obtain ⟨nz, upper⟩ := Spend.pushOpcode parse pos
    refine ⟨?_, upper⟩
    have : op.toNat ≠ 0 := fun h => nz (UInt8.toNat_inj.mp h)
    omega
  obtain ⟨_, _, u, _, pushed⟩ :=
    firstPush (token := token) (rest := []) constructed env images image second code stack safe
      (fun a b c via => ⟨(apart a b c via).1.clear, (apart a b c via).2.clear⟩)
      outside rfl size rfl (by simp) small ra parse push limit
  rw [Spend.scriptCheck_payload flags ordered selected spent sig pk parse small pos limit,
    on, empty]
  refine ⟨vm, pair, main, alt, s, constructed, ?_⟩
  obtain ⟨_, _, _, _, success⟩ := constructed
  have item : DisjointRead main 24 (child old) 440 := by
    simpa using outside.storeField 0 24 (by decide)
  simpa using FirstPush.finish pushed success env images image second safe clear item drop
    checks link run small pos limit

end BtcLean.Impl.ISA.X86.Execute
