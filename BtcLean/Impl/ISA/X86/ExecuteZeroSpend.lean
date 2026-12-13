import BtcLean.Impl.ISA.X86.ExecuteFalseReturn
import BtcLean.Impl.ISA.Spend.Constants

/-!
  # Linked x86-64 btcd rejection of a single OP_0 spend

  The selected input has an empty scriptSig and the corresponding
  coin has the one-byte locking script OP_0. The caller invokes the
  public Execute method on the engine returned by NewEngine.
  The four allocations and two error copies are external transitions.
  The client instructions use the checked x86-64 blocks.

  Checked claims:
  * The linked calls return ErrEvalFalse for this selected input.
  * The returned error table agrees with the independent scriptCheck
    verdict for any specification flags and witness.
  * Execute restores the caller stack and base pointers, goroutine,
    FS base, Go zero register and live reads outside the old frame.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs : Word} {f : Flags} {respond : State → Option State}

/-- The constructor returns an engine. The caller passes it to
Execute with a fresh link. Checked client instructions and two external
copies lead to the last RET and its observed error interface. -/
def ZeroRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script cap ra : Word)
    (verdict : Bool) : Prop :=
  ∃ vm pair main alt s during finalLive before t,
    Returned p live respond old fs vm pair main alt r f m script 0 cap s ∧
    ViaErrors p during finalLive respond (invoke s ra) before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    Rejected live m old fs vm (r 5) ra (r 14) verdict t

open BtcLean.Script in
/-- With an empty selected scriptSig and a single OP_0 locking byte,
the pinned x86-64 constructor and Execute calls return the rejection
given by scriptCheck. The path requires sufficient stack, the write
barrier off, four allocations, two error copies and the CLEANSTACK,
SIGPUSHONLY, MINIMALDATA and WITNESS machine flags off. The specification
rejects for every choice of flags and witness. -/
theorem returns_zero (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [0])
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
    (second : Parsing p live m old (r 14) (r 0) [0])
    (size : r 3 = 1)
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
    returns_widthOne (sig := []) (pk := [0]) env e (.inr (by rw [size]; decide))
      clean push (by rw [size]; decide) stack lo hi second.access.guard room runtime apart free
      first second size (by decide) (by decide) support allocations minimal witness src canonical
  obtain ⟨during, finalLive, calls⟩ := copies vm pair main alt s constructed
  obtain ⟨before, t, path, decoded, last, result⟩ :=
    executeZero constructed env images second code stack free apart drop checks size ra link calls
  rw [Spend.scriptCheck_zero flags ordered selected spent sig pk]
  exact ⟨vm, pair, main, alt, s, during, finalLive, before, t, constructed, path, decoded,
    last, result⟩

end BtcLean.Impl.ISA.X86.Execute
