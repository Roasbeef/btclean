import BtcLean.Impl.ISA.RV64.ExecutePositiveReturn

/-!
  # RV64 btcd acceptance of a single positive constant

  The constructor and public Execute call use the selected
  empty scriptSig and a single OP_1 through OP_16 locking byte.
  The caller observes the returned error interface. The independent
  rule accepts provided witness checking does not reject an
  unexpected witness.

  Checked claims:
  * The linked public method returns nil on the returned engine.
  * The constructor and Execute calls agree with scriptCheck for
    the selected input under the stated flag and witness restrictions.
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

/-- With a single positive constant on a returned engine, Execute
returns a nil error through a checked return instruction. One byte
allocation and one ignored error conversion are external. -/
theorem executePositive (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [op])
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
    (size : r 11 = 1) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word) (link : ra &&& ~~~1 = ra)
    (calls : PositiveCalls p live respond m s.mem old vm main ra (r 27) op n (invoke s ra)) :
    ∃ buf before t, ViaPositive p respond old (r 27) buf (invoke s ra) before ∧
      (∃ k, fetch before = some (.jalr 0 1 0, k)) ∧ CheckedStep p before t ∧
      Accepted live m old vm ra (r 27) true t := by
  obtain ⟨buf, u, path, req⟩ := positiveCondition ret env images ctx code dispatch push
    support elem table stack free apart drop room size lo hi opcode ra calls
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨v, trace, popped⟩ := req.observe h env checks ctx clear calls.2.1 free lo hi
  have layout := ctx.access.layout
  obtain ⟨before, t, run, decoded, last, done⟩ :=
    popped.finish req.2.2.2.2.2.2 (returnedFrame h).engine clear free images checks
      (region layout.read env.read) (aligned layout.read layout.aligned) link
  exact ⟨buf, before, t, path.append (trace.trans run), decoded, last, done⟩

/-- The linked constructor returns a live engine. The caller invokes
Execute with the supplied link, and the verdict is read from the
returned error interface after its last checked instruction. -/
def PositiveRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old script cap ra : Word) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s buf before t,
    Returned p live respond old vm pair main alt r m script 0 cap s ∧
    ViaPositive p respond old (r 27) buf (invoke s ra) before ∧
    (∃ k, fetch before = some (.jalr 0 1 0, k)) ∧ CheckedStep p before t ∧
    Accepted live m old vm ra (r 27) verdict t

open BtcLean.Script in
/-- With an empty selected scriptSig and a single OP_1 through OP_16,
the RV64 constructor and Execute calls produce the acceptance given by
scriptCheck when witness checking is off or the witness is empty.
The machine path requires CLEANSTACK, SIGPUSHONLY, MINIMALDATA and
WITNESS off, sufficient stack, a disabled write barrier and successful
responses for five allocations and one error copy. -/
theorem returns_positive (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [op])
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
    (second : Parsing p live m old (r 27) (r 10) [op])
    (size : r 11 = 1)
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
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOne (sig := []) (pk := [op]) env e (.inr (by rw [size]; decide))
      clean pushOnly (by rw [size]; decide) stack second.access.guard room runtime apart free
      first second size (by decide) (by simp) support allocations minimal witness src even
  obtain ⟨buf, before, t, path, decoded, last, result⟩ :=
    executePositive constructed env images second code dispatch push support elem table stack
      free apart drop checks deeper size lo hi opcode ra link (calls vm pair main alt s constructed)
  have accept : scriptCheck flags coins i tx = true := by
    rw [Spend.scriptCheck_positive flags ordered selected spent sig pk lo hi opcode]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  rw [accept]
  exact ⟨vm, pair, main, alt, s, buf, before, t, constructed, path, decoded, last, result⟩

end BtcLean.Impl.ISA.RV64.Execute
