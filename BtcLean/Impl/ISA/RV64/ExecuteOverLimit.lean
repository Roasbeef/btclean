import BtcLean.Impl.ISA.RV64.ExecuteOverFinish
import BtcLean.Impl.ISA.RV64.EngineWidthOneHash
import BtcLean.Impl.ISA.Spend.ZeroNops

/-!
  # RV64 btcd rejection on the first NOP above the operation limit

  OP_0 contributes no operations. After 201 successful OP_NOPs the
  last NOP consumes the final byte, stores 202 and converts error 15.
  The DropImages bundle supplies the conversion entry, trampoline
  and error table. The path never calls DropN.

  Checked claims:
  * The constructor returns an engine and nil. Execute returns the
    operation count error with its actual index, cursor and count.
  * The selected empty scriptSig and locking bytes give the same
    rejection in the independent Script check.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra g : Word} {s t start : State} {pk : List UInt8}
  {respond : State → Option State} {k n : Nat}

/-- The stack frame, live ranges and ordinary conversion response
are sufficient to run Execute until the caller gets error 15. -/
def OverCalls (p : Permissions) (live protect : Word → Prop) (respond : State → Option State)
    (old vm main : Word) (start : State) : Prop :=
  DispatchStack p live old vm main ∧ Clear old main 24 ∧
  OverLive live protect old vm ∧ Runtime p respond protect start

/-- The checked constructor and execution have a single external
conversion during Execute, followed by a checked return instruction. -/
def OverRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old script cap ra : Word) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s protect before t,
    Returned p live respond old vm pair main alt r m script 0 cap s ∧
    ViaConversion p protect respond (btcdRV64ExecuteOpcodeBase + 402) 15 0x5a5886 35
      (invoke s ra) before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
    OverRejected live m old vm ra (r 27) verdict t

/-- Execute on OP_0 followed by 202 OP_NOPs returns the converted
error from the final opcode. The first 201 NOPs pass the count
test. The last increments the count before taking the error path. -/
theorem executeZeroOverLimit
    (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) (0 :: List.replicate 202 97))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (drop : DropImages p live old m)
    (size : r 11 = word 203) (ra : Word) (even : ra &&& ~~~1 = ra)
    (calls : OverCalls p live protect respond old vm main (invoke s ra)) :
    ∃ before t, ViaConversion p protect respond (btcdRV64ExecuteOpcodeBase + 402)
      15 0x5a5886 35 (invoke s ra) before ∧
      (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
      OverRejected live m old vm ra (r 27) false t := by
  obtain ⟨frame, item, regions, runtime⟩ := calls
  have length : (0 :: List.replicate 202 97 : List UInt8).length = 203 := by simp
  have limit : (0 :: List.replicate 202 97 : List UInt8).length ≤ 10000 := by omega
  have suffix (i : Nat) (lo : 0 < i) (hi : i < (0 :: List.replicate 202 97 : List UInt8).length) :
      (0 :: List.replicate 202 97 : List UInt8)[i] = 97 := by
    cases i with
    | zero => omega
    | succ i => simp only [List.getElem_cons_succ, List.getElem_replicate]
  obtain ⟨t, path, req⟩ :=
    firstNop ret env images ctx code dispatch table stack free apart frame item
      (by rw [length, size]) (by omega) limit rfl ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, run, checked⟩ :=
    req.through (n := 201) success env images ctx code dispatch table free clear frame item
      suffix (by omega) limit (by decide) (by decide)
  obtain ⟨v, step, ready⟩ := checked.advance success images ctx clear free limit (by omega)
  obtain ⟨w, via, copied⟩ :=
    SingletonReady.boxOver ready (path.trans (run.trans step)) success env images ctx code table
      free clear frame limit (by omega) (suffix 202 (by decide) (by omega)) drop regions runtime
  have layout := ctx.access.layout
  obtain ⟨before, y, tail, decoded, retPC, done⟩ :=
    copied.finish images code drop frame (region layout.read env.read)
      (aligned layout.read layout.aligned) even
  exact ⟨before, y, via.append tail, decoded, retPC, done⟩

open BtcLean.Script in
/-- With an empty selected scriptSig and OP_0 followed by 202 NOPs,
NewEngine succeeds and Execute returns the operation count error.
The machine uses four allocations and one conversion, sufficient
stack, and the write barrier, CLEANSTACK, SIGPUSHONLY, MINIMALDATA
and WITNESS disabled. The independent Script check rejects for any
specification flags and witness. -/
theorem returns_zeroOverLimit (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate 202 97)
    (env : Setup p live old m)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0)
    (stack : r 2 = old + 200)
    (room : (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat)
    (runtime : Objects p live respond old r m)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (free : StackClear live old)
    (first : Parsing p live m old (r 27) e.script [])
    (second : Parsing p live m old (r 27) (r 10) (0 :: List.replicate 202 97))
    (size : r 11 = word 203)
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old r m)
    (src : Transaction p live old (r 13)) (even : r 1 &&& ~~~1 = r 1)
    (images : Images p live old m)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (drop : DropImages p live old m)
    (ra : Word) (link : ra &&& ~~~1 = ra)
    (copy : ∀ vm pair main alt s,
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
      ∃ protect, OverCalls p live protect respond old vm main (invoke s ra)) :
    OverRun p live respond m r old e.script e.cap ra (scriptCheck flags coins i tx) := by
  have length : (0 :: List.replicate 202 97 : List UInt8).length = 203 := by simp
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOneUnlessHash (sig := []) env e (.inr (by rw [size]; decide)) clean push
      (.inr (by simp [isPayToScriptHash])) stack second.access.guard room runtime apart free
      first second (by rw [length, size]) (by decide) (by omega) support allocations minimal
      witness src even
  obtain ⟨protect, calls⟩ := copy vm pair main alt s constructed
  obtain ⟨before, t, path, decoded, last, result⟩ :=
    executeZeroOverLimit constructed env images second code dispatch table stack
      free apart drop size ra link calls
  rw [Spend.scriptCheck_zeroOverLimit flags ordered selected spent sig pk]
  exact ⟨vm, pair, main, alt, s, protect, before, t, constructed, path, decoded, last, result⟩

end BtcLean.Impl.ISA.RV64.Execute
