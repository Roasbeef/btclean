import BtcLean.Impl.ISA.RV64.EngineParsing

/-!
  # Both linked parser calls in the RV64 constructor

  The constructor first parses the selected unlocking script and
  then the locking script. The allocator must place the two live
  objects outside the parser's reserved stack as well as the
  constructor frame.

  Checked claims:
  * The two parser calls retain both array elements and the engine.
  * With the stated script lengths and widths, the constructor reaches
    the script assignment after exactly two allocation responses.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {sp vm pair script cap : Word} {sig pk : List UInt8} {respond : State → Option State}

/-- Both scripts have parsed, the original headers survive and the
linked constructor can now assign the script array to the engine. -/
structure Parsed (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop where
  /-- The loop has reached the script assignment. -/
  pc : t.pc = btcdRV64NewEngineBase + 1006
  /-- The constructor stack is restored after the second allocation. -/
  top : t.regs 2 = sp
  /-- The caller's goroutine is still running. -/
  thread : t.regs 27 = r 27
  /-- The constructor reloaded the selected scriptSig length. -/
  sigLen : t.regs 5 = len
  /-- The script slice has two elements. -/
  size : t.regs 12 = 2
  /-- The constructor reloaded the two-element array pointer. -/
  base : t.regs 15 = pair
  /-- The engine occupies a fresh aligned allocation. -/
  engine : Allocated p live sp vm 440
  /-- The array occupies distinct storage. -/
  array : Allocated p (withObject live vm 440) sp pair 48
  /-- The engine retains the original field stores and zeros. -/
  initialized : Initialized t.mem vm r
  /-- The unlocking script belongs to the selected input. -/
  unlocking : SliceAt t.mem pair script len cap
  /-- The locking script is the one supplied by the caller. -/
  locking : SliceAt t.mem (pair + 24) (r 10) (r 11) (r 12)
  /-- The local array slot points to the two headers. -/
  pairSlot : readLE t.mem (sp + 184) 8 = pair
  /-- The local engine slot still refers to the initialized object. -/
  vmSlot : readLE t.mem (sp + 192) 8 = vm
  /-- The constructor retained its argument spills. -/
  saved : Spills t.mem sp r script len cap
  /-- Live reads beyond the frame are unchanged since entry. -/
  kept : Preserved live sp 296 m t.mem

/-- Both scripts have parsed and the constructor has reloaded the
array base, unlocking length and engine data for assignment. -/
def ParsedWith (model : Memory → Prop) (p : Permissions) (live : Word → Prop)
    (sp vm pair : Word) (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) :
    Prop :=
  t.pc = btcdRV64NewEngineBase + 1006 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
  t.regs 5 = len ∧ t.regs 12 = 2 ∧ t.regs 15 = pair ∧
  PairData model p live sp vm pair m r script len cap t.mem

/-- The two linked parser calls preserve both headers and every
engine property retained across each call. The constructor then
reaches the script assignment with that property intact. -/
theorem AtLoopWith.parsePair {s : State} {model : Memory → Prop}
    (env : Setup p live sp m)
    (free : StackClear live sp)
    (retain : ∀ {cursor i heap out}, AfterParse sp cursor i heap out →
      model heap → model out)
    (array : Clear sp pair 48)
    (first : ParseStep p live m sp r script cap sig)
    (second : ParseStep p live m sp r (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (start : AtLoopWith model p live sp vm pair m r script (word sig.length) cap s) :
    CheckedArrives p s (ParsedWith model p live sp vm pair m r script (word sig.length) cap) := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, top, g, ptr, idx, fresh, alloc, init, unlock, lock, pairSlot, vmSlot,
    saved, kept⟩ := start
  dsimp only at addr top g ptr idx init unlock lock pairSlot vmSlot saved kept
  subst pc
  have read := alloc.1.2.1
  have left : Clear sp pair 24 := by
    have h := array.field (off := 0) (j := 24) (by decide)
    simpa using h
  have right : Clear sp (pair + 24) 24 := array.field (by decide)
  obtain ⟨⟨pc, cur, mid⟩, run, dest, stack, thread, _, next, inc, _, h⟩ :=
    first (i := 0) kept sigOk (by simpa using read.field 0 24 (by decide))
      alloc.2.2.1 left.1 unlock saved pairSlot top g ptr idx (by decide)
  dsimp only at dest stack thread next inc h
  subst pc
  have align : (pair + 24).toNat % 8 = 0 :=
    (Spend.rvSlot (n := 8) read alloc.2.2.1 (by decide) (by decide) (by decide)).1
  have keep := h.preserved free kept
  have args := h.spills saved
  have slots := h.pointers pairSlot vmSlot
  have header := h.slice right lock
  obtain ⟨⟨pc, cur', out⟩, run', dest', stack', thread', length, _, done, base, j⟩ :=
    second (i := 1) keep pkOk (read.field 24 24 (by decide)) align right.1
      (by rw [← size]; exact header) args slots.1 stack thread next inc (by decide)
  dsimp only at dest' stack' thread' length done base j
  subst pc
  have final := j.preserved free keep
  have image := (env.after final).engine
  obtain ⟨t, tail, leave, rsp, tg, sigLen, count, pairPtr, mem⟩ :=
    exitParse (r := cur') image.1 image.2.1 done
  have addresses := j.pointers slots.1 slots.2
  refine ⟨t, run.trans (run'.trans tail), leave, rsp.trans stack', tg.trans thread',
    sigLen.trans length, count, pairPtr.trans base, fresh, alloc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [mem]
  · exact retain j (retain h init)
  · exact j.slice left (h.slice left unlock)
  · exact j.slice right header
  · exact addresses.1
  · exact addresses.2
  · exact j.spills args
  · exact final

/-- Two checked iterations with the original slice capacities and the
loop exit leave the engine, scripts and caller's live slots intact. -/
theorem AtLoop.parsePair {s : State} (env : Setup p live sp m) (free : StackClear live sp)
    (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (first : ParseStep p live m sp r script cap sig)
    (second : ParseStep p live m sp r (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (start : AtLoop p live sp vm pair m r script (word sig.length) cap s) :
    CheckedArrives p s (Parsed p live sp vm pair m r script (word sig.length) cap) := by
  obtain ⟨addr, top, g, ptr, idx, fresh, alloc, init, unlock, lock,
    pairSlot, vmSlot, args, kept⟩ := start
  obtain ⟨t, path, dest, stack, thread, length, done, pairPtr, engine', array', init',
    unlock', lock', pairSlot', vmSlot', args', kept'⟩ :=
    AtLoopWith.parsePair (model := fun heap => Initialized heap vm r) env free
      (fun step h => step.engine engine h) array first second size sigOk pkOk
      (s := s) ⟨addr, top, g, ptr, idx, fresh, alloc, init, unlock, lock, pairSlot, vmSlot,
        args, kept⟩
  exact ⟨t, path, dest, stack, thread, length, done, pairPtr, engine', array', init',
    unlock', lock', pairSlot', vmSlot', args', kept'⟩

/-- If both scripts consist of width-one opcodes and fit the size
limit, the two parser calls reach the script assignment with the engine,
the array, the argument slots and the caller's link intact. -/
theorem AtLoop.parseBoth {s : State} (env : Setup p live sp m) (free : StackClear live sp)
    (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (first : Parsing p live m sp (r 27) script sig)
    (second : Parsing p live m sp (r 27) (r 10) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (start : AtLoop p live sp vm pair m r script (word sig.length) cap s) :
    CheckedArrives p s (Parsed p live sp vm pair m r script (word sig.length) cap) := by
  apply start.parsePair env free engine array _ _ size sigOk pkOk
  · intro heap cursor pair script sigLen sigCap i rs
    exact first.step env
  · intro heap cursor pair script sigLen sigCap i rs
    exact second.step env

/-- Extending the final checked segment leaves both external calls and
their allocation evidence unchanged. -/
theorem ViaPair.append {s t : State} (path : ViaPair p live respond sp vm pair r m s)
    (trace : CheckedTrace p s t) : ViaPair p live respond sp vm pair r m t := by
  obtain ⟨u, first, entry, back, run, call, response, resumes, ptr, fresh, last⟩ := path
  exact ⟨u, first, entry, back, run, call, response, resumes, ptr, fresh, last.trans trace⟩

/-- From a nonempty pair with both scripts within the size limit,
all opcodes of width one, CLEANSTACK and SIGPUSHONLY off, locking
length other than 23, disabled barrier and enough stack, two fresh
allocations outside the reserved stack suffice to reach the script
assignment with the original headers intact. -/
theorem parseScripts {i count : Nat} (env : Setup p live sp m)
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
    (first : Parsing p live m sp (r 27) e.script sig)
    (second : Parsing p live m sp (r 27) (r 10) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000) :
    ∃ vm pair t, ViaPair p live respond sp vm pair r m t ∧
      Parsed p live sp vm pair m r e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, t, path, ready⟩ := enterLoop env e nonempty clean push short stack guard
    room runtime
  obtain ⟨engine, array⟩ := apart vm pair t path
  obtain ⟨s, run, ok⟩ := ready.parseBoth env free engine array first second size sigOk pkOk
  exact ⟨vm, pair, s, path.append run, ok⟩

end BtcLean.Impl.ISA.RV64.NewEngine
