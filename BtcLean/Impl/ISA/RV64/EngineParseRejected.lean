import BtcLean.Impl.ISA.RV64.EngineParseInvalid
import BtcLean.Impl.ISA.Spend.ParseFailure

/-!
  # Malformed base scripts rejected by the RV64 constructor

  The constructor checks the selected scriptSig before the locking
  script. It allocates an engine and a pair of slice headers. The
  first malformed script then causes two runtime calls to construct
  the error. Neither execution stack is allocated.

  Checked claims:
  * A malformed scriptSig returns the parser error before reading
    the locking bytes. This path binds only the locking length.
  * If the scriptSig parses, a malformed scriptPubKey returns the
    parser error at the second iteration.
  * Both checked machine paths require CLEANSTACK and SIGPUSHONLY
    off and exclude 23-byte locking scripts. Their rejection agrees
    with scriptCheck on the selected transaction input for every
    specification flag set and witness.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m : Memory} {sp : Word}
  {r : Nat → Word} {respond : State → Option State}

private theorem nonempty {bytes : List UInt8} (invalid : ¬Spend.Parses bytes)
    (size : bytes.length ≤ 10000) : word bytes.length ≠ 0 := by
  intro zero
  have h := congrArg BitVec.toNat zero
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bytes.length < 2 ^ 64)] at h
  change bytes.length = 0 at h
  rw [List.length_eq_zero_iff.mp h] at invalid
  exact invalid Spend.parses_nil

/-- With CLEANSTACK and SIGPUSHONLY off and a locking length other than
23, a bounded malformed scriptSig causes a checked rejection agreeing
with scriptCheck. Only the locking length is tested before this error. -/
theorem returns_malformed_sig {flags : BtcLean.Script.Flags} {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i tx.body.inputs.val.length
      input.scriptSig.code.val.length)
    (size : r 11 = word coin.output.scriptPubKey.code.val.length)
    (short : word coin.output.scriptPubKey.code.val.length ≠ 23)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (even : r 1 &&& ~~~1 = r 1)
    (runtime : Objects p live respond sp r m)
    (image : ParserImage p live m sp (r 27))
    (err : ErrorImage p live protect m sp)
    (responses : ErrorResponses p live protect respond sp r m)
    (first : InvalidInput p live m sp (r 27) e.script e.cap input.scriptSig.code.val)
    (sigOk : input.scriptSig.code.val.length ≤ 10000) :
    RejectedParse p live protect respond sp r m e.script input.scriptSig.code.val
      (Script.scriptCheck flags coins i tx) := by
  rw [Spend.scriptCheck_parseFailure flags ordered selected spent (.inl first.invalid)]
  obtain ⟨vm, pair, t, s, path, start, trace, req⟩ :=
    enterParser env e (.inl (nonempty first.invalid sigOk)) clean push (by rwa [size])
      stack guard room sigOk runtime
  exact first.run image err env responses start.kept sigOk start.saved stack even
    (path.append trace) req

/-- With CLEANSTACK and SIGPUSHONLY off, bounded scripts and a locking
length other than 23, a complete scriptSig followed by a malformed
scriptPubKey causes a checked rejection agreeing with scriptCheck. -/
theorem returns_malformed_pk {flags : BtcLean.Script.Flags} {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i tx.body.inputs.val.length
      input.scriptSig.code.val.length)
    (size : r 11 = word coin.output.scriptPubKey.code.val.length)
    (short : word coin.output.scriptPubKey.code.val.length ≠ 23)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (even : r 1 &&& ~~~1 = r 1)
    (runtime : Objects p live respond sp r m)
    (image : ParserImage p live m sp (r 27))
    (err : ErrorImage p live protect m sp)
    (responses : ErrorResponses p live protect respond sp r m)
    (free : StackClear live sp)
    (apart : ∀ vm pair t, ViaPair p live respond sp vm pair r m t → Clear sp pair 48)
    (first : ParseInput p live m sp (r 27) e.script e.cap input.scriptSig.code.val)
    (second : InvalidInput p live m sp (r 27) (r 10) (r 12) coin.output.scriptPubKey.code.val)
    (sigOk : input.scriptSig.code.val.length ≤ 10000)
    (pkOk : coin.output.scriptPubKey.code.val.length ≤ 10000) :
    RejectedParse p live protect respond sp r m (r 10) coin.output.scriptPubKey.code.val
      (Script.scriptCheck flags coins i tx) := by
  rw [Spend.scriptCheck_parseFailure flags ordered selected spent (.inr second.invalid)]
  obtain ⟨vm, pair, ⟨pc, rs, heap⟩, path, start⟩ :=
    enterLoop env e (.inr (by rw [size]; exact nonempty second.invalid pkOk))
      clean push (by rwa [size]) stack guard room runtime
  have array := apart vm pair _ path
  obtain ⟨addr, top, g, ptr, idx, _, alloc, _, unlock, lock, pairSlot, _, saved, kept⟩ := start
  dsimp only at addr top g ptr idx unlock lock pairSlot saved kept
  subst pc
  have read := alloc.1.2.1
  have left : Clear sp pair 24 := by
    simpa using array.field (off := 0) (j := 24) (by decide)
  have right : Clear sp (pair + 24) 24 := array.field (by decide)
  obtain ⟨⟨pc, cur, mid⟩, run, dest, rsp, thread, _, next, inc, _, done⟩ :=
    first.step (i := 0) image env kept sigOk (by simpa using read.field 0 24 (by decide))
      alloc.2.2.1 left.1 unlock saved pairSlot top g ptr idx (by decide)
  dsimp only at dest rsp thread next inc done
  subst pc
  have align : (pair + 24).toNat % 8 = 0 :=
    (Spend.rvSlot (n := 8) read alloc.2.2.1 (by decide) (by decide) (by decide)).1
  have keep := done.preserved free kept
  have header := done.slice right lock
  rw [size] at header
  have loaded := (env.after keep).engine
  obtain ⟨s, call, req⟩ := requestParse (i := 1) loaded.1 loaded.2.1 loaded.2.2.2 env.write
    env.aligned (read.field 24 24 (by decide)) align right.1 header rsp next inc (by decide) pkOk
  rw [thread] at req
  exact second.run image err env responses keep pkOk (done.spills saved) stack even
    (path.append (run.trans call)) req

end BtcLean.Impl.ISA.RV64.NewEngine
