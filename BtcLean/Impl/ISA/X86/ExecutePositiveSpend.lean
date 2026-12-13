import BtcLean.Impl.ISA.X86.ExecutePositiveReturn
import BtcLean.Impl.ISA.Spend.Constants

/-!
  # Linked x86-64 btcd acceptance of a positive constant

  The selected input has an empty scriptSig and its spent coin
  has one of the sixteen positive constant opcodes. The caller
  invokes Execute on the engine returned by NewEngine.

  Checked claims:
  * The checked instructions with five allocations and one error
    copy return a nil error to the caller.
  * When witness checking is off or the witness is empty, the
    observed error table agrees with scriptCheck.
  * The caller recovers RSP, RBP, the goroutine, FS, XMM15 and
    live reads outside the constructor frame.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs : Word} {f : Flags} {respond : State → Option State}

/-- The constructor returns the engine passed to Execute. The
caller observes the error interface after the final checked RET. -/
def PositiveRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script cap ra : Word)
    (verdict : Bool) : Prop :=
  ∃ vm pair main alt s buf before t,
    Returned p live respond old fs vm pair main alt r f m script 0 cap s ∧
    ViaPositive p respond old fs (r 14) buf (invoke s ra) before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    Accepted live m old fs vm (r 5) ra (r 14) verdict t

open BtcLean.Script in
/-- With an empty selected scriptSig and a single OP_1 through OP_16,
the x86-64 constructor and Execute calls produce the acceptance given by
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
    (second : Parsing p live m old (r 14) (r 0) [op])
    (size : r 3 = 1)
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
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOne (sig := []) (pk := [op]) env e (.inr (by rw [size]; decide))
      clean pushOnly (by rw [size]; decide) stack low high second.access.guard room runtime apart
      free first second size (by decide) (by simp) support allocations minimal witness src canonical
  obtain ⟨buf, before, t, path, decoded, last, result⟩ :=
    executePositive constructed env images second code push support elem stack free apart
      drop checks deeper size lo hi opcode ra link (calls vm pair main alt s constructed)
  have accept : scriptCheck flags coins i tx = true := by
    rw [Spend.scriptCheck_positive flags ordered selected spent sig pk lo hi opcode]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  rw [accept]
  exact ⟨vm, pair, main, alt, s, buf, before, t, constructed, path, decoded, last, result⟩

end BtcLean.Impl.ISA.X86.Execute
