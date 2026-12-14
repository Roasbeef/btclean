import BtcLean.Impl.ISA.RV64.ExecuteNopFinish
import BtcLean.Impl.ISA.RV64.ExecuteZeroSpend
import BtcLean.Impl.ISA.Spend.ZeroNop

/-!
  # Linked RV64 btcd rejection of the OP_0 OP_NOP spend

  The selected transaction input has an empty scriptSig. Its coin
  has two locking bytes. After construction, Execute runs both
  opcodes and observes a false value on the main stack.

  Checked claims:
  * NewEngine returns an engine and nil. Execute returns ErrEvalFalse
    to its caller and agrees with scriptCheck on this spend.
  * The linked calls use four successful allocations and two error
    copies under the original runtime and permission contracts.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old : Word} {respond : State → Option State}

open BtcLean.Script in
/-- With an empty selected scriptSig and OP_0 OP_NOP, the
linked RV64 constructor succeeds and Execute returns the rejection
given by scriptCheck. This path requires sufficient stack, the write barrier
off, four successful allocations, two successful copies and the
CLEANSTACK, SIGPUSHONLY, MINIMALDATA and WITNESS machine flags off.
The rejection in the specification is independent of flags and witness. -/
theorem returns_zeroNop (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [0, 97])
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
    (second : Parsing p live m old (r 27) (r 10) [0, 97])
    (size : r 11 = 2)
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
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOne (sig := []) (pk := [0, 97]) env e (.inr (by rw [size]; decide))
      clean push (by rw [size]; decide) stack second.access.guard room runtime apart free
      first second size (by decide) (by decide) support allocations minimal witness src even
  obtain ⟨during, finalLive, calls⟩ := copies vm pair main alt s constructed
  obtain ⟨before, t, path, decoded, last, result⟩ :=
    executeZeroNop constructed env images second code dispatch table stack free apart drop
      checks size ra link calls
  rw [Spend.scriptCheck_zeroNop flags ordered selected spent sig pk]
  exact ⟨vm, pair, main, alt, s, during, finalLive, before, t, constructed, path, decoded,
    last, result⟩

end BtcLean.Impl.ISA.RV64.Execute
