import BtcLean.Impl.ISA.X86.ExecuteOverLimit
import BtcLean.Impl.ISA.Spend.NumberSuffix

/-!
  # The x86-64 operation count failure after a numeric push

  An initial OP_1 through OP_16 allocates one numeric byte. It
  remains present through 201 OP_NOPs and the final token read.
  The excess operation fails before any final truth check.

  Checked claims:
  * The checked constructor succeeds and Execute returns error 15.
  * The number allocation and count error copy are the only
    external transitions during Execute.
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
  {old fs vm pair script cap main alt ra : Word} {s : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- The number allocation preserves the original inputs. The
conversion contract applies after a checked path to the last token. -/
def NumberOverCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old fs vm main g : Word) (start : State) : Prop :=
  NumberStack p live old vm main ∧ DisjointRead main 24 (child old) 440 ∧
  ∃ protect during, NumberLive live protect old vm main ∧ DropLive live during old vm main ∧
    NumberRuntime p protect respond (numberBase old) fs g start ∧
    ∀ buf t, ViaNumber p protect respond (numberBase old) fs g buf start t →
      Runtime p respond during t

/-- After the constructor succeeds, the checked path allocates the
number, copies the count error and returns through Execute's RET. -/
def NumberOverRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script cap ra : Word)
    (verdict : Bool) : Prop :=
  ∃ vm pair main alt s protect during buf token before t,
    Returned p live respond old fs vm pair main alt r f m script 0 cap s ∧
    ViaNumber p protect respond (numberBase old) fs (r 14) buf (invoke s ra) token ∧
    ViaConversion p during respond (btcdAMD64ExecuteOpcodeBase + 312) 15 0xacd11f 35
      token before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    OverRejected live m old fs vm (r 5) ra (r 14) verdict t

open BtcLean.Script in
/-- With an empty scriptSig and a positive constant followed by
202 OP_NOPs, the linked constructor and Execute agree with the
independent rejection for all choices of witness. -/
theorem returns_numberOverLimit (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate 202 97)
    (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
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
    (second : Parsing p live m old (r 14) (r 0) (op :: List.replicate 202 97))
    (size : r 3 = word 203)
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old fs r f m)
    (src : Transaction p live old (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (images : Images p live old m) (code : DispatchImages p live old m)
    (push : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (elem : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size))
    (deeper : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (drop : DropImages p live old m)
    (ra : Word) (link : ra.toNat < 2 ^ 47)
    (calls : ∀ vm pair main alt s,
      Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
      NumberOverCalls p live respond old fs vm main (r 14) (invoke s ra)) :
    NumberOverRun p live respond m r f old fs e.script e.cap ra (scriptCheck flags coins i tx) := by
  have length : (op :: List.replicate 202 97).length = 203 := by
    rw [List.length_cons, List.length_replicate]
  have nonzero : r 3 ≠ 0 := by rw [size]; decide
  have skip := (Spend.noTemplates_numberSuffix 202 opcode hi).1
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOneUnlessHash (sig := []) env e (.inr nonzero) clean pushOnly (.inr skip)
      stack low high second.access.guard room runtime apart free first second (by rw [length, size])
      (by decide) (by omega) support allocations minimal witness src canonical
  obtain ⟨frame, item, protect, during, regions, alive, allocate, copy⟩ :=
    calls vm pair main alt s constructed
  obtain ⟨buf, token, start, ready, _⟩ :=
    numberOverPrefix constructed env images second code push support elem stack free apart
      frame regions item deeper size lo hi opcode ra allocate alive
  have clear := (objectsClear constructed apart).1
  have built := constructed
  obtain ⟨_, _, _, _, success⟩ := built
  obtain ⟨before, t, path, decoded, last, result⟩ :=
    ready.failCount .refl success env images second code free clear item drop alive
      (copy buf token start) link
  rw [Spend.scriptCheck_numberOverLimit flags ordered selected spent sig pk lo hi opcode]
  exact ⟨vm, pair, main, alt, s, protect, during, buf, token, before, t, constructed, start,
    path, decoded, last, result⟩

end BtcLean.Impl.ISA.X86.Execute
