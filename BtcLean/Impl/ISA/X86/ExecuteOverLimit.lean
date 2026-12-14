import BtcLean.Impl.ISA.X86.ExecuteOverFinish
import BtcLean.Impl.ISA.X86.ExecuteOverPrefix

/-!
  # The x86-64 btcd operation limit after OP_0

  NewEngine parses the entire script. Execute then consumes the
  initial push and 201 NOPs before counting the first excess opcode.
  There is a single error conversion and no final Boolean test.

  Checked claims:
  * The two checked calls return the independent rejection with
    operation count 202, one stack item and the caller frame restored.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t start : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}

/-- The first item lies outside the shared frame and the conversion
preserves the live stack slots, engine and original images. -/
def OverCalls (p : Permissions) (live during : Word → Prop) (respond : State → Option State)
    (old vm main : Word) (start : State) : Prop :=
  DisjointRead main 24 (child old) 440 ∧ DropLive live during old vm main ∧
    Runtime p respond during start

/-- Execution reaches one error conversion after a successful
constructor and returns the copied error through the public RET. -/
def OverRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script cap ra : Word)
    (verdict : Bool) : Prop :=
  ∃ vm pair main alt s during before t,
    Returned p live respond old fs vm pair main alt r f m script 0 cap s ∧
    ViaConversion p during respond (btcdAMD64ExecuteOpcodeBase + 312) 15 0xacd11f 35
      (invoke s ra) before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    OverRejected live m old fs vm (r 5) ra (r 14) verdict t

open BtcLean.Script in
/-- With empty scriptSig and OP_0 followed by 202 OP_NOPs, the
checked constructor returns an engine and Execute rejects the
selected spend with error 15, in agreement with scriptCheck. -/
theorem returns_zeroOverLimit (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate 202 97)
    (env : Setup p live old m)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false)
    (stack : r 4 = old + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (room : (readLE m (r 14 + 16) 8).toNat < (old + 136).toNat)
    (runtime : Objects p live respond old fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (free : StackClear live old)
    (first : Parsing p live m old (r 14) e.script [])
    (second : Parsing p live m old (r 14) (r 0) (0 :: List.replicate 202 97))
    (size : r 3 = word 203)
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old fs r f m)
    (src : Transaction p live old (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (images : Images p live old m) (code : DispatchImages p live old m)
    (drop : DropImages p live old m)
    (ra : Word) (link : ra.toNat < 2 ^ 47)
    (copies : ∀ vm pair main alt s,
      Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
      ∃ during, OverCalls p live during respond old vm main (invoke s ra)) :
    OverRun p live respond m r f old fs e.script e.cap ra (scriptCheck flags coins i tx) := by
  have length : (0 :: List.replicate 202 97 : List UInt8).length = 203 := by
    rw [List.length_cons, List.length_replicate]
  have nonzero : r 3 ≠ 0 := by rw [size]; decide
  have skip : isPayToScriptHash (0 :: List.replicate 202 97) = false := by
    rw [isPayToScriptHash]
    simp only [List.length_cons, List.length_replicate]
    rfl
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOneUnlessHash (sig := []) env e (.inr nonzero) clean push (.inr skip)
      stack lo hi second.access.guard room runtime apart free first second (by rw [length, size])
      (by decide) (by omega) support allocations minimal witness src canonical
  obtain ⟨during, item, regions, copy⟩ := copies vm pair main alt s constructed
  obtain ⟨_, u, prefixRun, ready⟩ :=
    zeroOverPrefix constructed env images second code stack free apart item regions size ra
  have clear := (objectsClear constructed apart).1
  have built := constructed
  obtain ⟨_, _, _, _, success⟩ := built
  obtain ⟨before, t, path, decoded, last, result⟩ :=
    NopTokenFor.failCount ready prefixRun success env images second code free clear item drop
      regions copy link
  rw [Spend.scriptCheck_zeroOverLimit flags ordered selected spent sig pk]
  exact ⟨vm, pair, main, alt, s, during, before, t, constructed, path, decoded, last, result⟩

end BtcLean.Impl.ISA.X86.Execute
