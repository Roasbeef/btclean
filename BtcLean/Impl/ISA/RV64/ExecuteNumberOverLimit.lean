import BtcLean.Impl.ISA.RV64.ExecuteOverFinish
import BtcLean.Impl.ISA.RV64.ExecuteNumberCheck
import BtcLean.Impl.ISA.RV64.ExecuteSingletonLoop
import BtcLean.Impl.ISA.RV64.EngineWidthOneHash
import BtcLean.Impl.ISA.Spend.NumberSuffix

/-!
  # RV64 btcd count failure after a positive number

  The leading OP_1 through OP_16 produces one stack item without
  charging the operation budget. The first 201 NOPs preserve the
  singleton header. The last NOP converts error 15 before dispatch.

  Checked claims:
  * The constructor returns an engine and nil. Execute allocates
    the payload, converts the count error and returns it.
  * The observed rejection agrees with the selected input's Script
    verdict for all specification flags and witnesses.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old vm pair script cap main alt : Word} {s : State}
  {respond : State → Option State} {n : Nat} {op : UInt8}

/-- The initial positive push needs fresh payload storage. After
the push, the error conversion must preserve the engine and the
four remaining return links. -/
def NumberOverCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m heap : Memory) (old vm main ra g : Word) (op : UInt8) (n : Nat) (start : State) : Prop :=
  NumberStack p live old vm main ∧ Clear old main 24 ∧
  ∃ protect, NumberLive live protect old vm main ∧
    NumberRuntime p protect respond (numberBase old) g start ∧
    ∀ buf t, ViaNumber p protect respond (numberBase old) g buf start t →
      AfterPositive p live protect m heap old vm main ra g buf op n t →
      ∃ during, OverLive live during old vm ∧ Runtime p respond during t

/-- The constructor and Execute return through checked instructions.
Execute uses one number allocation and one count error conversion. -/
def NumberOverRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old script cap ra : Word) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s buf protect during mid before t,
    Returned p live respond old vm pair main alt r m script 0 cap s ∧
    ViaNumber p protect respond (numberBase old) (r 27) buf (invoke s ra) mid ∧
    ViaConversion p during respond (btcdRV64ExecuteOpcodeBase + 402) 15 0x5a5886 35 mid before ∧
    (∃ k, fetch before = some (.jalr 0 1 0, k)) ∧ CheckedStep p before t ∧
    OverRejected live m old vm ra (r 27) verdict t

/-- After the positive constant and 201 completed NOPs, the last
NOP raises the operation count to 202. The checked Execute return
delivers the boxed error 15. -/
theorem executeNumberOverLimit
    (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) (op :: List.replicate 202 97))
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
    (drop : DropImages p live old m)
    (room : (readLE m (r 27 + 16) 8).toNat < (dispatchBase old).toNat)
    (size : r 11 = word 203) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word) (link : ra &&& ~~~1 = ra)
    (calls : NumberOverCalls p live respond m s.mem old vm main ra (r 27) op n (invoke s ra)) :
    ∃ buf protect during mid before t,
      ViaNumber p protect respond (numberBase old) (r 27) buf (invoke s ra) mid ∧
      ViaConversion p during respond (btcdRV64ExecuteOpcodeBase + 402) 15 0x5a5886 35 mid before ∧
      (∃ k, fetch before = some (.jalr 0 1 0, k)) ∧ CheckedStep p before t ∧
      OverRejected live m old vm ra (r 27) false t := by
  have length : (op :: List.replicate 202 97).length = 203 := by simp
  have limit : (op :: List.replicate 202 97).length ≤ 10000 := by omega
  have suffix (i : Nat) (lo : 0 < i) (hi : i < (op :: List.replicate 202 97).length) :
      (op :: List.replicate 202 97)[i] = 97 := by
    cases i with
    | zero => omega
    | succ i => simp only [List.getElem_cons_succ, List.getElem_replicate]
  obtain ⟨frame, item, protect, regions, runtime, copy⟩ := calls
  obtain ⟨buf, t, path, result⟩ := firstNumber ret env images ctx code dispatch push support
    elem table stack free apart frame regions room (by rw [length, size]) limit
    lo hi opcode ra runtime
  obtain ⟨during, alive, helper⟩ := copy buf t path result
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨v, run, _, first⟩ :=
    result.checked h env images ctx regions frame clear item (by rw [length, size])
  obtain ⟨w, trace, last, _⟩ :=
    first.through (n := 201) h env images ctx code dispatch table free clear frame.caller item
      suffix (by omega) limit (by decide) (by decide)
  have updated := last.2.2.2.2.1.index (returnedFrame h).engine clear (itemEngine h) (word 202)
  obtain ⟨x, step, _, ready⟩ :=
    last.advance updated h images ctx clear free limit (by omega)
  obtain ⟨y, via, copied⟩ :=
    ready.boxOver (run.trans (trace.trans step)) h env images ctx code table free clear
      frame.caller limit (by omega) (suffix 202 (by decide) (by omega)) drop alive helper
  have layout := ctx.access.layout
  obtain ⟨before, u, tail, decoded, retPC, done⟩ :=
    copied.finish images code drop frame.caller (region layout.read env.read)
      (aligned layout.read layout.aligned) link
  exact ⟨buf, protect, during, t, before, u, path, via.append tail, decoded, retPC, done⟩

open BtcLean.Script in
/-- On an empty selected scriptSig and OP_1 through OP_16 followed
by 202 NOPs, the linked constructor succeeds and Execute rejects
as scriptCheck does for all specification flags and witnesses.
The machine has sufficient stack, successful allocations and
conversion, and the write barrier, CLEANSTACK, SIGPUSHONLY,
MINIMALDATA and WITNESS disabled. -/
theorem returns_numberOverLimit (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate 202 97)
    (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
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
    (second : Parsing p live m old (r 27) (r 10) (op :: List.replicate 202 97))
    (size : r 11 = word 203)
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
    (drop : DropImages p live old m)
    (ra : Word) (link : ra &&& ~~~1 = ra)
    (calls : ∀ vm pair main alt s,
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
      NumberOverCalls p live respond m s.mem old vm main ra (r 27) op n (invoke s ra)) :
    NumberOverRun p live respond m r old e.script e.cap ra (scriptCheck flags coins i tx) := by
  have length : (op :: List.replicate 202 97).length = 203 := by simp
  have nonzero : r 11 ≠ 0 := by rw [size]; decide
  have skip := (Spend.noTemplates_numberSuffix 202 opcode hi).1
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOneUnlessHash (sig := []) env e (.inr nonzero) clean pushOnly (.inr skip)
      stack second.access.guard room runtime apart free first second (by rw [length, size])
      (by decide) (by omega) support allocations minimal witness src even
  obtain ⟨buf, protect, during, mid, before, t, path, via, decoded, last, result⟩ :=
    executeNumberOverLimit constructed env images second code dispatch push support elem table
      stack free apart drop deeper size lo hi opcode ra link
      (calls vm pair main alt s constructed)
  rw [Spend.scriptCheck_numberOverLimit flags ordered selected spent sig pk lo hi opcode]
  exact ⟨vm, pair, main, alt, s, buf, protect, during, mid, before, t, constructed, path, via,
    decoded, last, result⟩

end BtcLean.Impl.ISA.RV64.Execute
