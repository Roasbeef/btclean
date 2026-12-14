import BtcLean.Impl.ISA.X86.ExecuteNopLoop
import BtcLean.Impl.ISA.X86.ExecuteNopSpend
import BtcLean.Impl.ISA.X86.EngineParseComplete
import BtcLean.Impl.ISA.Spend.ZeroNops

/-!
  # Linked x86-64 btcd rejection of OP_0 followed by OP_NOPs

  The locking script starts with the empty push. Each subsequent
  operation preserves that item and advances the count. At the end
  the public Execute call returns ErrEvalFalse.

  Checked claims:
  * For one through 201 OP_NOPs the linked Step loop reaches DropN
    with the original nil slice and an empty alternate stack.
  * With an empty selected scriptSig the constructor and Execute
    return the rejection given by scriptCheck. This includes the
    23-byte locking script. The runtime supplies four allocations
    and two error copies.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}
  {n k : Nat}

private theorem nopByte {i : Nat} (positive : 0 < i)
    (inside : i < (0 :: List.replicate n 97 : List UInt8).length) :
    (0 :: List.replicate n 97 : List UInt8)[i] = 97 := by
  cases i with
  | zero => omega
  | succ i => simp

/-- OP_0 and a nonempty sequence of at most 201 OP_NOPs reach the
linked DropN helper with the nil item still on the main stack. -/
theorem zeroNopsDropped (positive : 0 < n) (bound : n ≤ 201)
    (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) (0 :: List.replicate n 97))
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440)
    (drop : DropImages p live old m) (regions : DropLive live protect old vm main)
    (size : r 3 = word (n + 1)) (ra : Word)
    (runtime : Runtime p respond protect (invoke s ra)) :
    NopDropped p live protect respond m old fs vm main (r 5) ra (r 14) (invoke s ra) := by
  have length : (0 :: List.replicate n 97 : List UInt8).length = n + 1 := by simp
  have limit : (0 :: List.replicate n 97 : List UInt8).length ≤ 10000 := by omega
  obtain ⟨_, t, start, token⟩ :=
    firstNop ret env images ctx code stack free apart item (by rw [length, size])
      (by omega) limit rfl (nopByte (by decide) (by omega)) ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, run, checked⟩ :=
    token.loop success env images ctx code free clear item regions
      (fun _ lo hi => nopByte (by omega) hi) length positive bound
  obtain ⟨_, v, path, call⟩ :=
    checked.drop (returnedFrame success).engine env images ctx length limit
  obtain ⟨_, _, _, _, _, _, _, _, data, _⟩ := checked
  exact call.afterNops (start.trans (run.trans path)) data success env ctx drop regions free
    clear item runtime

/-- For a nonempty OP_NOP suffix within the operation limit, the
linked Execute wrapper restores the caller and returns error 10. -/
theorem executeZeroNops {during finalLive : Word → Prop}
    (positive : 0 < n) (bound : n ≤ 201)
    (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) (0 :: List.replicate n 97))
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (size : r 3 = word (n + 1)) (ra : Word) (link : ra.toNat < 2 ^ 47)
    (calls : ZeroCalls p live during finalLive respond m old fs vm main (r 5) ra
      (r 14) (invoke s ra)) :
    ∃ before t, ViaErrors p during finalLive respond (invoke s ra) before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
      Rejected live m old fs vm (r 5) ra (r 14) false t := by
  have ⟨item, regions, _, first, _⟩ := calls
  have result := zeroNopsDropped positive bound ret env images ctx code stack free apart item
    drop regions size ra first
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  exact rejectNops success env images ctx free clear drop checks link calls result

open BtcLean.Script in
/-- With an empty selected scriptSig and OP_0 followed by one through
201 OP_NOPs, the linked constructor and Execute reject as scriptCheck
does for every choice of specification flags and witness. The machine
has sufficient stack, the barrier off and CLEANSTACK, SIGPUSHONLY,
MINIMALDATA and WITNESS disabled. -/
theorem returns_zeroNops (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin} (positive : 0 < n) (bound : n ≤ 201)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate n 97)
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
    (second : Parsing p live m old (r 14) (r 0) (0 :: List.replicate n 97))
    (size : r 3 = word (n + 1))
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
  have length : (0 :: List.replicate n 97 : List UInt8).length = n + 1 := by simp
  have nonzero : r 3 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (size.symm.trans eq)
    simp [word] at len
    omega
  have skip : isPayToScriptHash (0 :: List.replicate n 97) = false := by
    simp [isPayToScriptHash]
  obtain ⟨vm, pair, main, alt, s, constructed⟩ :=
    returns_widthOneUnlessHash (sig := []) env e (.inr nonzero) clean push (.inr skip)
      stack lo hi second.access.guard room runtime apart free first second (by rw [length, size])
      (by decide) (by omega) support allocations minimal witness src canonical
  obtain ⟨during, finalLive, calls⟩ := copies vm pair main alt s constructed
  obtain ⟨before, t, path, decoded, last, result⟩ :=
    executeZeroNops positive bound constructed env images second code stack free apart drop
      checks size ra link calls
  rw [Spend.scriptCheck_zeroNops flags bound ordered selected spent sig pk]
  exact ⟨vm, pair, main, alt, s, during, finalLive, before, t, constructed, path, decoded,
    last, result⟩

end BtcLean.Impl.ISA.X86.Execute
