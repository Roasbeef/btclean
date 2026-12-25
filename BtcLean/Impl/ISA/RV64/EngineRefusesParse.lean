import BtcLean.Impl.ISA.RV64.EngineParseComplete
import BtcLean.Impl.ISA.RV64.EngineParseInvalid
import BtcLean.Impl.ISA.Spend.CandidateParse
import BtcLean.Impl.ISA.Spend.ParseFailure

/-!
  # NewEngine refuses every spend with a cut-off script on RV64

  The constructor first tests an output script of 23 bytes for the P2SH form. The earlier
  theorems exclude this length. Here the output script can have any length.

  Checked claims:
  * When the input script ends inside a push, NewEngine returns the parser's error, and the
    Script rule refuses the spend. The output script must not be an active P2SH output.
  * The same holds for a complete input script and an output script that ends inside a push.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m : Memory} {sp : Word}
  {r : Nat → Word} {respond : State → Option State} {flags : Script.Flags} {coins : List Coin}
  {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {sig pk : List UInt8}

private theorem full {bytes : List UInt8} (invalid : ¬Spend.Parses bytes)
    (size : bytes.length ≤ 10000) : word bytes.length ≠ 0 := by
  intro zero
  have h := congrArg BitVec.toNat zero
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bytes.length < 2 ^ 64)] at h
  change bytes.length = 0 at h
  rw [List.length_eq_zero_iff.mp h] at invalid
  exact invalid Spend.parses_nil

/-- The bytes of a cut-off output script that the test for P2SH reads. -/
theorem InvalidInput.outsideHash (ctx : InvalidInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (limit : pk.length ≤ 10000) : OutsideHash p live m sp r := by
  intro _ candidate
  have len : pk.length = 23 := by
    have eq := congrArg BitVec.toNat (size.symm.trans candidate)
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pk.length < 2 ^ 64)] at eq
    exact eq
  have access := (ctx.access.lookup 0 (by omega)).2.2.1
  have backing := ctx.backing
  have away := ctx.outside.1
  rw [len] at access backing away
  refine ⟨access, backing, away, (Verify.P2SH.matches_of_bytes ctx.contents len).trans ?_⟩
  exact Bool.eq_false_iff.mpr fun lock => ctx.invalid (Spend.parses_of_scriptHash lock)

/-- Two scripts outside the active P2SH form reach the first call of the parser's loop. -/
theorem enterOutside {count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (nonempty : word len ≠ 0 ∨ r 11 ≠ 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (outside : OutsideHash p live m sp r) (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : Objects p live respond sp r m) :
    ∃ vm pair t, ViaPair p live respond sp vm pair r m t ∧
      AtLoop p live sp vm pair m r e.script (word len) e.cap t := by
  obtain ⟨vm, t, path, first⟩ :=
    requestScriptsUnlessHash env e nonempty clean push outside stack guard room runtime.1
  obtain ⟨pair, u, run, ready⟩ := first.toLoop env (runtime.2 vm t path)
  exact ⟨vm, pair, u, ⟨t, path, run⟩, ready⟩

/-- NewEngine refuses a spend whose input script ends inside a push, and so does the
Script rule. -/
theorem refuses_cut_input (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i tx.body.inputs.val.length
      sig.length)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (outside : OutsideHash p live m sp r) (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) (even : r 1 &&& ~~~1 = r 1)
    (runtime : Objects p live respond sp r m) (image : ParserImage p live m sp (r 27))
    (err : ErrorImage p live protect m sp)
    (responses : ErrorResponses p live protect respond sp r m)
    (first : InvalidInput p live m sp (r 27) e.script e.cap sig) (short : sig.length ≤ 10000) :
    RejectedParse p live protect respond sp r m e.script sig (scriptCheck flags coins i tx) := by
  subst left
  rw [Spend.scriptCheck_parseFailure flags ordered selected spent (.inl first.invalid)]
  obtain ⟨vm, pair, t, path, start⟩ := enterOutside env e (.inl (full first.invalid short)) clean
    push outside stack guard room runtime
  obtain ⟨s, trace, req⟩ := start.first env short
  exact first.run image err env responses start.kept short start.saved stack even
    (path.append trace) req

/-- NewEngine refuses a spend with a complete input script and an output script that ends
inside a push, and so does the Script rule. -/
theorem refuses_cut_output (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (right : coin.output.scriptPubKey.code.val = pk) (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i tx.body.inputs.val.length
      sig.length)
    (size : r 11 = word pk.length)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0) (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) (even : r 1 &&& ~~~1 = r 1)
    (runtime : Objects p live respond sp r m) (image : ParserImage p live m sp (r 27))
    (err : ErrorImage p live protect m sp)
    (responses : ErrorResponses p live protect respond sp r m) (free : StackClear live sp)
    (apart : ∀ vm pair t, ViaPair p live respond sp vm pair r m t → Clear sp pair 48)
    (first : ParseInput p live m sp (r 27) e.script e.cap sig)
    (second : InvalidInput p live m sp (r 27) (r 10) (r 12) pk)
    (short : sig.length ≤ 10000 ∧ pk.length ≤ 10000) :
    RejectedParse p live protect respond sp r m (r 10) pk (scriptCheck flags coins i tx) := by
  subst right
  rw [Spend.scriptCheck_parseFailure flags ordered selected spent (.inr second.invalid)]
  obtain ⟨vm, pair, ⟨pc, rs, heap⟩, path, start⟩ :=
    enterOutside env e (.inr (by rw [size]; exact full second.invalid short.2)) clean push
      (second.outsideHash size short.2) stack guard room runtime
  have array := apart vm pair _ path
  obtain ⟨addr, top, g, ptr, idx, _, alloc, _, unlock, lock, pairSlot, _, saved, kept⟩ := start
  dsimp only at addr top g ptr idx unlock lock pairSlot saved kept
  subst pc
  have read := alloc.1.2.1
  have left : Clear sp pair 24 := by
    simpa using array.field (off := 0) (j := 24) (by decide)
  have right : Clear sp (pair + 24) 24 := array.field (by decide)
  obtain ⟨⟨pc, cur, mid⟩, run, dest, rsp, thread, _, next, inc, _, done⟩ :=
    first.step (i := 0) image env kept short.1 (by simpa using read.field 0 24 (by decide))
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
    env.aligned (read.field 24 24 (by decide)) align right.1 header rsp next inc (by decide)
      short.2
  rw [thread] at req
  exact second.run image err env responses keep short.2 (done.spills saved) stack even
    (path.append (run.trans call)) req

end BtcLean.Impl.ISA.RV64.NewEngine
