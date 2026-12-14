import BtcLean.Impl.ISA.X86.EngineParseInput
import BtcLean.Impl.ISA.X86.EngineWidthOne

/-!
  # Successful x86-64 NewEngine return for complete scripts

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

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs vm pair script len cap main alt : Word} {s : State}
  {f : Flags}
  {sig pk : List UInt8}

/-- When both scripts parse to the end, each has at most 10000 bytes
and at least one is nonempty, the constructor returns an initialized
engine and nil error. The locking length differs from 23, the barrier
is off, and CLEANSTACK, SIGPUSHONLY, MINIMALDATA and WITNESS are
disabled. The runtime supplies four fresh allocations with the
specified preservation guarantees. -/
theorem returns_complete {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false) (short : r 3 ≠ 23)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      ClearAt true sp vm 440 ∧ ClearAt true sp pair 48)
    (free : StackClearAt true live sp)
    (image : ParserImage p live m sp (r 14))
    (first : ParseInput p live m sp (r 14) e.script e.cap sig)
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false)
    (src : Transaction p live sp (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    ∃ vm pair main alt t, Returned p live respond sp fs vm pair main alt r f m
      e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, s, pairPath, ready⟩ := enterLoop env e nonempty clean push short stack
    lo hi guard room runtime
  obtain ⟨engine, array⟩ := apart vm pair s pairPath
  obtain ⟨_, t, steps, parsed⟩ := ready.parsePair (record := true) env free engine array
    (first.step image env) (second.step image env) size sigOk pkOk
  obtain ⟨_, u, trace, atMain⟩ := parsed.toMain env support minimal
  have objects := pairPath.append (steps.trans trace)
  obtain ⟨mainCall, next⟩ := allocations vm pair u objects
  obtain ⟨main, v, firstStack, atAlt⟩ := atMain.toAlt env support mainCall
  obtain ⟨alt, w, secondStack, start⟩ := atAlt.toTokenizer env witness (next main v firstStack)
  have path : ViaStacks p live respond sp fs vm pair main alt r f m w :=
    ⟨u, v, objects, firstStack, secondStack⟩
  obtain ⟨_, u, run, copy⟩ := start.initialize env
  obtain ⟨_, v, stores, done⟩ := copy.finish env src
  obtain ⟨before, out, tail, ret, last, ok⟩ := done.finish env stack canonical
  exact ⟨vm, pair, main, alt, out, before, path.append (run.trans (stores.trans tail)),
    ret, last, ok⟩

end BtcLean.Impl.ISA.X86.NewEngine
