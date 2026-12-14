import BtcLean.Impl.ISA.RV64.EngineWidthOne

/-!
  # Nonmatching P2SH templates in the RV64 width-one constructor

  The length 23 test alone cannot exclude a script made of one-byte
  opcodes. The linked template check uses the original live bytes to
  establish that NewEngine skips push-only processing.

  Checked claims:
  * The protected locking script supplies all reads of the template check.
  * With P2SH off or a nonmatching scriptPubKey, the bounded width-one
    pair reaches a checked successful constructor return.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp : Word} {sig pk : List UInt8}

/-- A width-one locking script of candidate length supplies the
access permissions and live bytes for the inlined hash test. -/
theorem Parsing.outsideHash (ctx : Parsing p live m sp (r 27) (r 10) pk)
    (size : r 11 = word pk.length) (limit : pk.length ≤ 10000)
    (skip : ((r 15).truncate 32).zeroExtend 64 &&& 1 = 0 ∨
      Script.isPayToScriptHash pk = false) : OutsideHash p live m sp r := by
  intro enabled candidate
  have len : pk.length = 23 := by
    have eq := congrArg BitVec.toNat (size.symm.trans candidate)
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pk.length < 2 ^ 64)] at eq
    exact eq
  have access := (ctx.access.lookup 0 (by omega)).2.2.1
  have backing := ctx.backing
  have away := ctx.outside.1
  rw [len] at access backing away
  exact ⟨access, backing, away, (Verify.P2SH.matches_of_bytes ctx.contents len).trans
    (skip.resolve_left enabled)⟩

/-- Two bounded width-one scripts with a nonempty pair return a
fresh engine when P2SH is off or the locking bytes fail the hash
template. This includes all 23-byte nonmatches. CLEANSTACK,
SIGPUSHONLY, MINIMALDATA, WITNESS and the write barrier are off.
The four allocations must supply fresh storage and preserve live
memory. -/
theorem returns_widthOneUnlessHash {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 11 ≠ 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (skip : ((r 15).truncate 32).zeroExtend 64 &&& 1 = 0 ∨ Script.isPayToScriptHash pk = false)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : Objects p live respond sp r m)
    (apart : ∀ vm pair t, ViaPair p live respond sp vm pair r m t →
      Clear sp vm 440 ∧ Clear sp pair 48)
    (free : StackClear live sp)
    (first : Parsing p live m sp (r 27) e.script sig)
    (second : Parsing p live m sp (r 27) (r 10) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0)
    (src : Transaction p live sp (r 13)) (even : r 1 &&& ~~~1 = r 1) :
    ∃ vm pair main alt t, Returned p live respond sp vm pair main alt r m
      e.script (word sig.length) e.cap t := by
  obtain ⟨vm, t, path, req⟩ := requestScriptsUnlessHash env e nonempty clean push
    (second.outsideHash size pkOk skip) stack guard room runtime.1
  obtain ⟨pair, s, run, ready⟩ := req.toLoop env (runtime.2 vm t path)
  have pairPath : ViaPair p live respond sp vm pair r m s := ⟨t, path, run⟩
  obtain ⟨engine, array⟩ := apart vm pair s pairPath
  obtain ⟨t, steps, parsed⟩ := ready.parseBoth env free engine array
    first second size sigOk pkOk
  obtain ⟨u, trace, atMain⟩ := parsed.toMain env support minimal
  have objects := pairPath.append (steps.trans trace)
  obtain ⟨mainCall, next⟩ := allocations vm pair u objects
  obtain ⟨main, v, firstStack, atAlt⟩ := atMain.toAlt env support mainCall
  obtain ⟨alt, w, secondStack, start⟩ := atAlt.toTokenizer env witness (next main v firstStack)
  have path : ViaStacks p live respond sp vm pair main alt r m w :=
    ⟨u, v, objects, firstStack, secondStack⟩
  obtain ⟨u, run, copy⟩ := start.initialize env
  obtain ⟨v, stores, done⟩ := copy.finish env src
  obtain ⟨before, out, tail, ret, last, ok⟩ := done.finish env stack even
  exact ⟨vm, pair, main, alt, out, before, path.append (run.trans (stores.trans tail)),
    ret, last, ok⟩

end BtcLean.Impl.ISA.RV64.NewEngine
