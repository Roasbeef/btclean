import BtcLean.Impl.ISA.RV64.ExecuteNumberDrop
import BtcLean.Impl.ISA.RV64.EngineWidthOneHash
import BtcLean.Impl.ISA.Spend.NumberSuffix

/-!
  # RV64 btcd acceptance of a positive number followed by NOPs

  The locking script begins with OP_1 through OP_16 and has at most
  201 following OP_NOPs. It cannot match a P2SH template, even at
  length 23. The first positive number stays on the stack until the
  final condition check.

  Checked claims:
  * The linked constructor returns an engine and nil. Execute accepts
    through the actual checked return, including when the suffix is empty.
  * The result agrees with scriptCheck on the selected empty scriptSig
    when witness checking is off or the witness is empty.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory}
  {count : Nat} {tail : List UInt8}

/-- Execute consumes the positive opcode and up to 201 following NOPs
before returning a nil error. The only external responses are the
number allocation and the ignored DropN error copy. -/
theorem executeNumberSuffix (limit : count ≤ 201)
    (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) (op :: List.replicate count 97))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (push : Loaded live old m btcdRV64PushIntBase btcdRV64PushInt
      (TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
      (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (room : (readLE m (r 27 + 16) 8).toNat < (dispatchBase old).toNat)
    (size : r 11 = word (count + 1)) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word) (link : ra &&& ~~~1 = ra)
    (calls : PositiveCalls p live respond m s.mem old vm main ra (r 27) op n (invoke s ra)) :
    ∃ buf before t, ViaPositive p respond old (r 27) buf (invoke s ra) before ∧
      (∃ k, fetch before = some (.jalr 0 1 0, k)) ∧ CheckedStep p before t ∧
      Accepted live m old vm ra (r 27) true t := by
  have length : (op :: List.replicate count 97).length = count + 1 := by simp
  have head := firstByte ctx
  obtain ⟨frame, item, protect, regions, runtime, copy⟩ := calls
  obtain ⟨buf, t, path, result⟩ := firstNumber ret env images ctx code dispatch push support
    elem table stack free apart frame regions room (by rw [length, size]) (by omega)
    lo hi opcode ra runtime
  obtain ⟨during, alive, byte, helper⟩ := copy buf t path result
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨u, _, convert, dropped, data⟩ :=
    result.numberDropped h env images ctx code dispatch table regions frame clear item
      size limit free drop alive byte helper
  obtain ⟨_, v, run, _, last, done⟩ := dropped.positive data h env images head clear
  obtain ⟨w, tail, req⟩ := done.check env images head
  have checked : ViaPositive p respond old (r 27) buf (invoke s ra) w :=
    ⟨protect, during, t, path, convert.append ((run.tail last).trans tail)⟩
  obtain ⟨v, trace, popped⟩ := req.observe h env checks head clear item free lo hi
  have layout := ctx.access.layout
  obtain ⟨before, t, run, decoded, last, done⟩ :=
    popped.finish req.2.2.2.2.2.2 (returnedFrame h).engine clear free images checks
      (region layout.read env.read) (aligned layout.read layout.aligned) link
  exact ⟨buf, before, t, checked.append (trace.trans run), decoded, last, done⟩

open BtcLean.Script in
/-- With an empty selected scriptSig, a positive constant and zero to
201 NOPs, the linked constructor and Execute calls agree with scriptCheck
when witness checking is off or the selected witness is empty. The
machine path has CLEANSTACK, SIGPUSHONLY, MINIMALDATA, WITNESS and the
write barrier off, sufficient stack and successful runtime responses. -/
theorem returns_numberSuffix (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate count 97) (limit : count ≤ 201)
    (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (env : Setup p live old m)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (pushOnly : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0)
    (stack : r 2 = old + 200)
    (room : (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat)
    (runtime : Objects p live respond old r m)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (free : StackClear live old)
    (first : Parsing p live m old (r 27) e.script [])
    (second : Parsing p live m old (r 27) (r 10) (op :: List.replicate count 97))
    (size : r 11 = word (count + 1))
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old r m)
    (src : Transaction p live old (r 13)) (even : r 1 &&& ~~~1 = r 1)
    (images : Images p live old m)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (push : Loaded live old m btcdRV64PushIntBase btcdRV64PushInt
      (TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size))
    (elem : Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
      (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size))
    (deeper : (readLE m (r 27 + 16) 8).toNat < (dispatchBase old).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (ra : Word) (link : ra &&& ~~~1 = ra)
    (calls : ∀ vm pair main alt s,
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
      PositiveCalls p live respond m s.mem old vm main ra (r 27) op n (invoke s ra)) :
    PositiveRun p live respond m r old e.script e.cap ra (scriptCheck flags coins i tx) := by
  have length : (op :: List.replicate count 97).length = count + 1 := by simp
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (size.symm.trans eq)
    simp [word] at len
    omega
  have skip := (Spend.noTemplates_numberSuffix count opcode hi).1
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOneUnlessHash (sig := []) env e (.inr nonzero) clean pushOnly (.inr skip)
      stack second.access.guard room runtime apart free first second (by rw [length, size])
      (by decide) (by omega) support allocations minimal witness src even
  obtain ⟨buf, before, t, path, decoded, last, result⟩ :=
    executeNumberSuffix limit constructed env images second code dispatch push support elem table
      stack free apart drop checks deeper size lo hi opcode ra link
      (calls vm pair main alt s constructed)
  have accept : scriptCheck flags coins i tx = true := by
    rw [Spend.scriptCheck_numberSuffix flags ordered selected spent sig pk limit lo hi opcode]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  rw [accept]
  exact ⟨vm, pair, main, alt, s, buf, before, t, constructed, path, decoded, last, result⟩

end BtcLean.Impl.ISA.RV64.Execute
