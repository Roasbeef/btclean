import BtcLean.Impl.ISA.RV64.EngineWitnessFrame

/-!
  # RV64 NewEngine accepts an empty witness on a non-program

  Both scripts parse completely. With P2SH and WITNESS enabled the
  locking script matches neither template, and the selected witness
  is empty. The checked witness helper returns a nil error. The
  constructor then initializes the tokenizer and copies the original
  transaction using the same four allocation responses as before.

  Checked claims:
  * NewEngine returns the initialized engine and nil error after
    executing the witness check, with both empty stacks installed.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp : Word} {sig pk : List UInt8} {i count : Nat}

/-- With P2SH and WITNESS enabled, an empty selected witness and
a locking script outside both templates, NewEngine returns an initialized
engine and nil error. Both scripts parse to the end, each has at most
10000 bytes, and at least one is nonempty. CLEANSTACK, SIGPUSHONLY,
MINIMALDATA and the write barrier are disabled. -/
theorem returns_witnessAbsent (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 11 ≠ 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (plain : Script.isPayToScriptHash pk = false) (absent : Script.witnessProgram? pk = none)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : Objects p live respond sp r m)
    (apart : ∀ vm pair t, ViaPair p live respond sp vm pair r m t →
      Clear sp vm 440 ∧ Clear sp pair 48)
    (free : StackClear live sp)
    (image : ParserImage p live m sp (r 27))
    (first : ParseInput p live m sp (r 27) e.script e.cap sig)
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (p2sh : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (observed : e.WitnessFields live 0) (helper : BuildWitness.CheckImage p live m sp)
    (src : Transaction p live sp (r 13)) (even : r 1 &&& ~~~1 = r 1) :
    ∃ vm pair main alt t, Returned p live respond sp vm pair main alt r m
      e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, u, objects, atMain⟩ :=
    parseUnlessHash env e nonempty clean push (.inr plain) stack guard room runtime apart free image
      first second size sigOk pkOk support minimal
  obtain ⟨clear, pairClear⟩ := apart vm pair u objects
  obtain ⟨mainCall, next⟩ := allocations vm pair u objects
  obtain ⟨main, v, firstStack, atAlt⟩ := atMain.toAlt env support mainCall
  obtain ⟨alt, s, secondStack, called, allocMain, allocAlt, frameData⟩ :=
    AtAlt.toBuildWithFrame e atAlt env witness p2sh observed (next main v firstStack)
  have path : ViaStacks p live respond sp vm pair main alt r m s :=
    ⟨u, v, objects, firstStack, secondStack⟩
  obtain ⟨entry, link, top, tls, dst, _, _, _, ptr, len, _, bit, unset, _, alloc, kept⟩ :=
    called
  obtain ⟨before, ⟨pc, regs, out⟩, trace, _, last, back, rsp, g, nil, _, frame, old⟩ :=
    BuildWitness.returns_absent env image second helper free kept alloc clear unset entry top tls
      (by rw [link]; decide) dst ptr (len.trans size) bit absent
  dsimp only at back rsp g nil frame old
  rw [link] at back
  subst pc
  have now := frameData.afterWitness free clear pairClear frame old
  have loaded := (env.after now.kept).engine
  obtain ⟨t, run, dest, stack', tg, reg, same⟩ :=
    resumeWitness loaded.1 loaded.2.1 env.read env.aligned rsp nil now.vmSlot
  have start : AtTokenizer p live sp vm pair m r e.script (word sig.length) e.cap main alt t :=
    ⟨dest, stack', tg.trans (g.trans tls), reg, allocMain, allocAlt, by rw [same]; exact now⟩
  have through := path.append ((trace.tail last).trans run)
  obtain ⟨u, init, copy⟩ := start.initialize env
  obtain ⟨v, stores, done⟩ := copy.finish env src
  obtain ⟨before, out, tail, ret, last, ok⟩ := done.finish env stack even
  exact ⟨vm, pair, main, alt, out, before, through.append (init.trans (stores.trans tail)),
    ret, last, ok⟩

end BtcLean.Impl.ISA.RV64.NewEngine
