import BtcLean.Impl.ISA.X86.ExecuteNumberNops
import BtcLean.Impl.ISA.X86.ExecutePositiveSpend
import BtcLean.Impl.ISA.X86.EngineParseComplete
import BtcLean.Impl.ISA.Spend.NumberSuffix

/-!
  # Linked btcd acceptance of positive constants with OP_NOPs on x86-64

  The selected scriptSig is empty. The scriptPubKey starts with
  OP_1 through OP_16 followed by at most 201 OP_NOPs. Each checked
  iteration retains the single byte allocated by the first handler.

  Checked claims:
  * Execute returns a nil error after one allocation and conversion.
  * The constructor and Execute together require five allocations and
    one error conversion. Their verdict agrees with scriptCheck when
    witness checks are off or the witness is empty, including at
    the 23-byte P2SH length.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra : Word} {s : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n count : Nat}

/-- The caller receives a nil error for a positive constant with
at most 201 trailing OP_NOPs. The suffix adds no runtime calls. -/
theorem executeNumberSuffix (limit : count ≤ 201)
    (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) (op :: List.replicate count 97))
    (code : DispatchImages p live old m)
    (push : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size))
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (room : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (size : r 3 = word (count + 1)) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word) (link : ra.toNat < 2 ^ 47)
    (calls : PositiveCalls p live respond m s.mem old fs vm main (r 5) ra (r 14) op n
      (invoke s ra)) :
    ∃ buf before t, ViaPositive p respond old fs (r 14) buf (invoke s ra) before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
      Accepted live m old fs vm (r 5) ra (r 14) true t := by
  have length : (op :: List.replicate count 97).length = count + 1 := by simp
  obtain ⟨frame, item, protect, regions, runtime, copy⟩ := calls
  obtain ⟨buf, t, path, req⟩ := firstNumberHead ret env images ctx code push support elem
    stack free apart frame regions item room (by rw [length, size]) (by omega)
    lo hi opcode ra runtime
  obtain ⟨during, alive, byte, helper⟩ := copy buf t path req
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨u, convert, ready, payload⟩ := req.nops limit h env images ctx code regions
    frame clear item free size drop alive byte helper
  obtain ⟨_, v, run, removed⟩ := ready.remove h env checks ctx clear item free
  obtain ⟨_, w, pop, _, last, observed⟩ := removed.number payload lo hi env checks ctx
  obtain ⟨before, out, tail, decoded, finalStep, done⟩ :=
    observed.finish images checks (region ctx.access.layout.read env.read) link
  exact ⟨buf, before, out, ⟨protect, during, t, path,
    convert.append (run.trans ((pop.tail last).trans tail))⟩, decoded, finalStep, done⟩

open BtcLean.Script in
/-- Given an empty selected scriptSig and a positive constant with
at most 201 OP_NOPs, NewEngine and Execute accept when witness
enforcement is off or the witness is empty. This agrees with
scriptCheck for the selected coin. The machine path uses the same
flag settings and runtime responses as the one-byte acceptance. -/
theorem returns_numberSuffix (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n count : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate count 97)
    (limit : count ≤ 201) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (env : Setup p live old m)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (pushOnly : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false)
    (stack : r 4 = old + 200) (low : r 46 = 0) (high : r 47 = 0)
    (room : (readLE m (r 14 + 16) 8).toNat < (old + 136).toNat)
    (runtime : Objects p live respond old fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (free : StackClear live old)
    (first : Parsing p live m old (r 14) e.script [])
    (second : Parsing p live m old (r 14) (r 0) (op :: List.replicate count 97))
    (size : r 3 = word (count + 1))
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old fs r f m)
    (src : Transaction p live old (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (images : Images p live old m) (code : DispatchImages p live old m)
    (push : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (elem : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size))
    (deeper : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (ra : Word) (link : ra.toNat < 2 ^ 47)
    (calls : ∀ vm pair main alt s,
      Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
      PositiveCalls p live respond m s.mem old fs vm main (r 5) ra (r 14) op n (invoke s ra)) :
    PositiveRun p live respond m r f old fs e.script e.cap ra (scriptCheck flags coins i tx) := by
  have length : (op :: List.replicate count 97).length = count + 1 := by simp
  have nonzero : r 3 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (size.symm.trans eq)
    simp [word] at len
    omega
  have skip := (Spend.noTemplates_numberSuffix count opcode hi).1
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOneUnlessHash (sig := []) env e (.inr nonzero) clean pushOnly (.inr skip)
      stack low high second.access.guard room runtime apart free first second (by rw [length, size])
      (by decide) (by omega) support allocations minimal witness src canonical
  obtain ⟨buf, before, t, path, decoded, last, result⟩ :=
    executeNumberSuffix limit constructed env images second code push support elem stack free apart
      drop checks deeper size lo hi opcode ra link (calls vm pair main alt s constructed)
  have accept : scriptCheck flags coins i tx = true := by
    rw [Spend.scriptCheck_numberSuffix flags ordered selected spent sig pk limit lo hi opcode]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  rw [accept]
  exact ⟨vm, pair, main, alt, s, buf, before, t, constructed, path, decoded, last, result⟩

end BtcLean.Impl.ISA.X86.Execute
