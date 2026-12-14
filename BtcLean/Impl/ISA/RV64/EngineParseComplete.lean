import BtcLean.Impl.ISA.RV64.EngineParseInput
import BtcLean.Impl.ISA.RV64.EngineWidthOne

/-!
  # Successful RV64 NewEngine return for complete scripts

  The constructor parses the selected scriptSig and the supplied
  scriptPubKey before allocating the two execution stacks. Both
  scripts may contain arbitrary direct and length-prefixed pushes.

  Checked claims:
  * Under the stated flag, length, memory and allocation conditions,
    two complete scripts give a checked constructor return with a
    nonnil engine, fresh tokenizer and empty stacks.
  * The four typed allocations are the only external transitions.
    The interpreter can still reject the constructed spend.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp : Word} {sig pk : List UInt8}

/-- When both scripts parse to the end, each has at most 10000 bytes
and at least one is nonempty, the constructor returns an initialized
engine and nil error. The locking length differs from 23, the barrier
is off, and CLEANSTACK, SIGPUSHONLY, MINIMALDATA and WITNESS are
disabled. The runtime supplies four fresh allocations with the
specified preservation guarantees. -/
theorem returns_complete {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 11 ≠ 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0) (short : r 11 ≠ 23)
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
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0)
    (src : Transaction p live sp (r 13)) (even : r 1 &&& ~~~1 = r 1) :
    ∃ vm pair main alt t, Returned p live respond sp vm pair main alt r m
      e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, s, pairPath, ready⟩ := enterLoop env e nonempty clean push short stack
    guard room runtime
  obtain ⟨engine, array⟩ := apart vm pair s pairPath
  obtain ⟨t, steps, parsed⟩ := ready.parsePair env free engine array
    (first.step image env) (second.step image env) size sigOk pkOk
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
