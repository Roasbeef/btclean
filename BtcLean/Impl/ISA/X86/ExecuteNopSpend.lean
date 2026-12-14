import BtcLean.Impl.ISA.X86.ExecuteNopDrop
import BtcLean.Impl.ISA.X86.ExecuteZeroSpend
import BtcLean.Impl.ISA.Spend.ZeroNop

/-!
  # Linked x86-64 btcd rejection of OP_0 OP_NOP

  The selected input has an empty scriptSig and the selected coin's
  script pushes the empty byte string and executes OP_NOP. The first
  Step returns to the loop. The second completes the script and the
  final condition check observes false.

  Checked claims:
  * Under the allocation and error-copy contracts, NewEngine returns
    the engine and a nil error. Execute returns ErrEvalFalse.
  * The result agrees with the independent scriptCheck for any flags
    and witness in the specification.
  * The public Execute return restores the caller's stack and frame
    pointers, goroutine, FS base, zero vector and protected reads.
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

/-- After the empty alternate stack has reached DropN, the linked
condition check pops the nil item and returns error 10 through the
execution loop and public wrapper. -/
theorem rejectNops {during finalLive : Word → Prop}
    (success : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (link : ra.toNat < 2 ^ 47)
    (calls : ZeroCalls p live during finalLive respond m old fs vm main (r 5) ra
      (r 14) (invoke s ra))
    (result : NopDropped p live during respond m old fs vm main (r 5) ra (r 14) (invoke s ra)) :
    ∃ before t, ViaErrors p during finalLive respond (invoke s ra) before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
      Rejected live m old fs vm (r 5) ra (r 14) false t := by
  obtain ⟨item, _, finish, _, second⟩ := calls
  obtain ⟨a, _, path, dropped, data⟩ := result
  obtain ⟨_, b, finishStep, _, lastStep, done, _⟩ :=
    dropped.finish data success env images ctx clear
  obtain ⟨_, c, test, ready, _⟩ := done.check env images ctx clear item free
  obtain ⟨_, d, pop, removed⟩ := ready.remove success env checks ctx clear item free
  obtain ⟨_, v, flag, _, lastPop, observed⟩ := removed.empty env checks ctx
  have run := path.append
    ((finishStep.tail lastStep).trans (test.trans (pop.trans (flag.tail lastPop))))
  have layout := ctx.access.layout
  have read := region layout.read env.read
  obtain ⟨u, box, result⟩ :=
    observed.box checks drop read (region layout.write env.write) free clear finish
      (second v run observed)
  obtain ⟨before, t, tail, decoded, last, done⟩ := result.finish images drop checks read link
  exact ⟨before, t, ⟨v, run, box.append tail⟩, decoded, last, done⟩

/-- After both operations the final condition check pops the nil item,
observes false and returns error 10 through the execution loop and
public wrapper. The two conversions copy errors 28 and 10. -/
theorem executeZeroNop {during finalLive : Word → Prop}
    (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [0, 97])
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (size : r 3 = 2) (ra : Word) (link : ra.toNat < 2 ^ 47)
    (calls : ZeroCalls p live during finalLive respond m old fs vm main (r 5) ra
      (r 14) (invoke s ra)) :
    ∃ before t, ViaErrors p during finalLive respond (invoke s ra) before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
      Rejected live m old fs vm (r 5) ra (r 14) false t := by
  have ⟨item, regions, _, first, _⟩ := calls
  have result := zeroNopDropped ret env images ctx code stack free apart item drop regions size ra
    first
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  exact rejectNops success env images ctx free clear drop checks link calls result

open BtcLean.Script in
/-- With an empty selected scriptSig and an OP_0 OP_NOP locking script,
the pinned x86-64 constructor and Execute calls return the rejection
given by scriptCheck. The path requires sufficient stack, the write
barrier off, four allocations, two error copies and the CLEANSTACK,
SIGPUSHONLY, MINIMALDATA and WITNESS machine flags off. The specification
rejects for every choice of flags and witness. -/
theorem returns_zeroNop (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [0, 97])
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
    (second : Parsing p live m old (r 14) (r 0) [0, 97])
    (size : r 3 = 2)
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old fs r f m)
    (src : Transaction p live old (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (images : Images p live old m) (code : DispatchImages p live old m)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (ra : Word) (link : ra.toNat < 2 ^ 47)
    (copies : ∀ vm pair main alt s,
      Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
      ∃ during finalLive, ZeroCalls p live during finalLive respond m old fs vm main
        (r 5) ra (r 14) (invoke s ra)) :
    ZeroRun p live respond m r f old fs e.script e.cap ra (scriptCheck flags coins i tx) := by
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOne (sig := []) (pk := [0, 97]) env e (.inr (by rw [size]; decide))
      clean push (by rw [size]; decide) stack lo hi second.access.guard room runtime apart free
      first second size (by decide) (by decide) support allocations minimal witness src canonical
  obtain ⟨during, finalLive, calls⟩ := copies vm pair main alt s constructed
  obtain ⟨before, t, path, decoded, last, result⟩ :=
    executeZeroNop constructed env images second code stack free apart drop checks size ra link
      calls
  rw [Spend.scriptCheck_zeroNop flags ordered selected spent sig pk]
  exact ⟨vm, pair, main, alt, s, during, finalLive, before, t, constructed, path, decoded,
    last, result⟩

end BtcLean.Impl.ISA.X86.Execute
