import BtcLean.Impl.ISA.RV64.ExecuteNumberSuffix
import BtcLean.Impl.ISA.RV64.EngineWitnessAbsent

/-!
  # RV64 btcd acceptance with WITNESS and P2SH enabled

  The selected input has an empty scriptSig and an empty witness.
  OP_1 through OP_16 followed by at most 201 OP_NOPs matches neither
  a script hash nor a witness program. This includes the 23-byte
  locking scripts. Execute uses the engine returned after both tests.

  Checked claims:
  * The linked constructor succeeds after checking the empty witness.
  * Execute returns nil and agrees with the independent scriptCheck
    on the selected coin and input.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old ra : Word} {respond : State → Option State}

/-- The constructor receives the represented scripts, an empty selected
witness and the two template flags. Both calls have runtime support. -/
def NumberSuffixAbsentEntry (length : Nat) (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (op : UInt8) (n : Nat) (flags : Script.Flags) : Prop :=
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
  ParseInput p live m old (r 27) (r 10) (r 12) (op :: List.replicate length 97) ∧
  r 11 = word (length + 1) ∧
  StackSetup p live old m ∧ StackAllocations p live respond old r m ∧
  BuildWitness.CheckImage p live m old ∧ Transaction p live old (r 13) ∧
  r 1 &&& ~~~1 = r 1 ∧ Images p live old m ∧
  Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
    (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) ∧
  Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
    (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) ∧
  Loaded live old m btcdRV64PushIntBase btcdRV64PushInt
    (TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size) ∧
  Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
    (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size) ∧
  (readLE m (r 27 + 16) 8).toNat < (dispatchBase old).toNat ∧
  Span p.readable btcdRV64OpcodesBase (256 * 32) ∧
  DropImages p live old m ∧ CheckImages p live old m ∧ ra &&& ~~~1 = ra ∧
  ∀ vm pair main alt s, Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
    PositiveCalls p live respond m s.mem old vm main ra (r 27) op n (invoke s ra)

open BtcLean.Script in
/-- With WITNESS and P2SH enabled, NewEngine and Execute accept an
empty selected witness and scriptSig spending OP_1 through OP_16 with up
to 201 following NOPs. The checked verdict agrees with scriptCheck. -/
theorem returns_numberSuffixAbsent (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n count : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate count 97) (limit : count ≤ 201)
    (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (empty : (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : NumberSuffixAbsentEntry count p live respond m r old ra e op n flags) :
    PositiveRun p live respond m r old e.script e.cap ra (scriptCheck flags coins i tx) := by
  obtain ⟨env, observed, clean, pushOnly, minimal, witness, p2sh, stack, room, runtime, apart,
    free, image, first, second, size, support, allocations, helper, src, even, images, code,
    dispatch, push, elem, deeper, table, drop, checks, link, calls⟩ := entry
  have length : (op :: List.replicate count 97).length = count + 1 := by simp
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (size.symm.trans eq)
    simp [word] at len
    omega
  obtain ⟨ordinary, absent⟩ := Spend.noTemplates_numberSuffix count opcode hi
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_witnessAbsent (sig := []) env e (.inr nonzero) clean pushOnly ordinary absent
      stack second.access.guard room runtime apart free image first second (by rw [length, size])
      (by decide) (by omega) support allocations minimal (by rw [witness, on]; decide)
      (by rw [p2sh, hash]; decide) observed helper src even
  have width : Parse.WidthOne (op :: List.replicate count 97) := by
    intro i hi
    cases i with
    | zero => exact Parse.WidthOne.constant (op := op) (.inr (by omega)) 0 (by simp)
    | succ i =>
      simp only [List.getElem_cons_succ, List.getElem_replicate]
      decide +kernel
  have parsed : Parsing p live m old (r 27) (r 10) (op :: List.replicate count 97) :=
    ⟨second.access, image.parser, image.next, image.guard, image.apart, image.room,
      second.outside, second.backing, image.pointer, image.records, image.hits, second.contents,
      image.tables, width⟩
  obtain ⟨buf, before, t, path, decoded, last, result⟩ :=
    executeNumberSuffix limit constructed env images parsed code dispatch push support elem table
      stack free apart drop checks deeper size lo hi opcode ra link
      (calls vm pair main alt s constructed)
  rw [Spend.scriptCheck_numberSuffix flags ordered selected spent sig pk limit lo hi opcode,
    on, empty]
  exact ⟨vm, pair, main, alt, s, buf, before, t, constructed, path, decoded, last, result⟩

end BtcLean.Impl.ISA.RV64.Execute
