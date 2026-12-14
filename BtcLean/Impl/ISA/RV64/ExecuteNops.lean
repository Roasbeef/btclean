import BtcLean.Impl.ISA.RV64.ExecuteNopLoop
import BtcLean.Impl.ISA.RV64.ExecuteNopSpend
import BtcLean.Impl.ISA.RV64.EngineWidthOneHash
import BtcLean.Impl.ISA.Spend.ZeroNops

/-!
  # RV64 btcd rejection of OP_0 followed by OP_NOPs

  Each OP_NOP contributes one counted operation. The loop preserves
  the nil slice pushed by OP_0 all the way to the condition check.
  A 23-byte locking script fails the P2SH template at the first byte,
  so the same proof covers a suffix of 22 NOPs.

  Checked claims:
  * For one through 201 OP_NOPs, the constructor returns an engine
    and nil. Execute returns ErrEvalFalse to its caller.
  * On the selected empty scriptSig and this locking script, the
    linked result agrees with the independent scriptCheck.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra g : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State} {k n : Nat}

private theorem nopByte {i : Nat} (positive : 0 < i)
    (inside : i < (0 :: List.replicate n 97 : List UInt8).length) :
    (0 :: List.replicate n 97 : List UInt8)[i] = 97 := by
  cases i with
  | zero => omega
  | succ i => simp

/-- OP_0 and a nonempty suffix of at most 201 OP_NOPs reach the
Step continuation after the alternate stack drop. The original
nil item and protected caller data are still present. -/
theorem zeroNopsDropped (positive : 0 < n) (bound : n ≤ 201)
    (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) (0 :: List.replicate n 97))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (drop : DropImages p live old m)
    (regions : DropLive live protect old vm main) (item : Clear old main 24)
    (size : r 11 = word (n + 1)) (ra : Word) (runtime : Runtime p respond protect (invoke s ra)) :
    ∃ t, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s ra) t ∧
      t.pc = btcdRV64EngineStepBase + 292 ∧ t.regs 2 = base old ∧ t.regs 27 = r 27 ∧
      StepData live m old vm main ra t.mem := by
  have length : (0 :: List.replicate n 97 : List UInt8).length = n + 1 := by simp
  have limit : (0 :: List.replicate n 97 : List UInt8).length ≤ 10000 := by omega
  obtain ⟨t, path, req⟩ :=
    firstNop ret env images ctx code dispatch table stack free apart frame item
      (by rw [length, size]) (by omega) limit rfl ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have engine := (returnedFrame success).engine
  obtain ⟨u, run, checked⟩ :=
    req.loop success env images ctx code dispatch table free clear frame item
      (fun _ lo hi => nopByte lo hi) length positive bound
  obtain ⟨v, trace, call⟩ := checked.drop engine images length limit
  obtain ⟨_, _, _, _, data, _⟩ := checked
  have kept : Preserved live old 296 m (storeLE 8 u.mem (vm + 160) (word (n + 1))) :=
    engine.preserved data.2.2.2.2.2.2.2 (Framed.write (by decide) (fun _ _ _ => rfl))
  obtain ⟨w, result, dropped⟩ := call.run (path.trans (run.trans trace)) kept env drop ctx
    free regions.original regions.link runtime
  exact ⟨w, result, dropped.1, dropped.2.1.trans (drop_top old), dropped.2.2.1,
    StepData.dropped data dropped engine regions clear item (itemEngine success) free⟩

/-- Execute runs one through 201 NOPs following OP_0 and returns
ErrEvalFalse after the two linked error conversions. -/
theorem executeZeroNops {during finalLive : Word → Prop}
    (positive : 0 < n) (bound : n ≤ 201)
    (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) (0 :: List.replicate n 97))
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (drop : DropImages p live old m)
    (checks : CheckImages p live old m)
    (size : r 11 = word (n + 1)) (ra : Word) (even : ra &&& ~~~1 = ra)
    (calls : ZeroCalls p live during finalLive respond m old vm main ra (r 27) (invoke s ra)) :
    ∃ before t, ViaErrors p during finalLive respond (invoke s ra) before ∧
      (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
      Rejected live m old vm ra (r 27) false t := by
  obtain ⟨frame, item, regions, finish, first, second⟩ := calls
  obtain ⟨t, path, pc, top, thread, data⟩ :=
    zeroNopsDropped positive bound ret env images ctx code dispatch table stack free apart frame
      drop regions item size ra first
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, step, _, last, done⟩ := data.finish pc top thread success env images ctx clear
  obtain ⟨v, test, condition⟩ := done.check env images ctx
  obtain ⟨w, run, result⟩ := condition.observe success env checks ctx clear item free
  have observed : Observed live m old vm main ra (r 27) w :=
    ⟨v.mem, condition.2.2.2.2.2.2, result⟩
  have observedPath := path.append ((step.tail last).trans (test.trans run))
  obtain ⟨_, box, response⟩ :=
    observed.box success env checks drop ctx free clear finish (second w observedPath observed)
  have layout := ctx.access.layout
  obtain ⟨before, y, tail, decoded, retPC, done⟩ := response.finish images drop checks
    (region layout.read env.read) (aligned layout.read layout.aligned) even
  exact ⟨before, y, ⟨w, observedPath, box.append tail⟩, decoded, retPC, done⟩

open BtcLean.Script in
/-- With an empty selected scriptSig and OP_0 followed by one through
201 OP_NOPs, NewEngine succeeds and Execute rejects as scriptCheck does
for every choice of specification flags and witness. The machine has
sufficient stack, four successful allocations, two successful error
copies and the barrier, CLEANSTACK, SIGPUSHONLY, MINIMALDATA and
WITNESS disabled. -/
theorem returns_zeroNops (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} (positive : 0 < n) (bound : n ≤ 201)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate n 97)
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
    (second : Parsing p live m old (r 27) (r 10) (0 :: List.replicate n 97))
    (size : r 11 = word (n + 1))
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old r m)
    (src : Transaction p live old (r 13)) (even : r 1 &&& ~~~1 = r 1)
    (images : Images p live old m)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (ra : Word) (link : ra &&& ~~~1 = ra)
    (copies : ∀ vm pair main alt s,
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
      ∃ during finalLive, ZeroCalls p live during finalLive respond m old vm main ra
        (r 27) (invoke s ra)) :
    ZeroRun p live respond m r old e.script e.cap ra (scriptCheck flags coins i tx) := by
  have length : (0 :: List.replicate n 97 : List UInt8).length = n + 1 := by simp
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (size.symm.trans eq)
    simp [word] at len
    omega
  have skip : isPayToScriptHash (0 :: List.replicate n 97) = false := by
    simp [isPayToScriptHash]
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOneUnlessHash (sig := []) env e (.inr nonzero) clean push (.inr skip)
      stack second.access.guard room runtime apart free first second (by rw [length, size])
      (by decide) (by omega) support allocations minimal witness src even
  obtain ⟨during, finalLive, calls⟩ := copies vm pair main alt s constructed
  obtain ⟨before, t, path, decoded, last, result⟩ :=
    executeZeroNops positive bound constructed env images second code dispatch table stack
      free apart drop checks size ra link calls
  rw [Spend.scriptCheck_zeroNops flags bound ordered selected spent sig pk]
  exact ⟨vm, pair, main, alt, s, during, finalLive, before, t, constructed, path, decoded,
    last, result⟩

end BtcLean.Impl.ISA.RV64.Execute
