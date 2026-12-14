import BtcLean.Impl.ISA.X86.EngineParsing

/-!
  # Both linked parser calls in the x86-64 constructor

  The constructor first parses the selected unlocking script and
  then the locking script. The allocator must place the two live
  objects outside the parser's reserved stack as well as the
  constructor frame.

  Checked claims:
  * The two parser calls retain both array elements and any engine
    property that survives the parser frames.
  * With the stated script lengths and widths, the constructor reaches
    the script assignment after exactly two allocation responses.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt withObject)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {sp fs vm pair script cap : Word} {f : Flags} {sig pk : List UInt8}
  {respond : State → Option State}

/-- Both scripts have parsed, the original headers survive and the
linked constructor can now assign the script array to the engine. -/
structure Parsed (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop where
  /-- The loop has reached the script assignment. -/
  pc : t.pc = btcdAMD64NewEngineBase + 1316
  /-- The constructor stack is restored. -/
  top : t.regs 4 = sp + 8
  /-- The constructor frame pointer is restored. -/
  frame : t.regs 5 = sp + 192
  /-- The caller's goroutine is still running. -/
  thread : t.regs 14 = r 14
  /-- The thread segment is unchanged. -/
  segment : t.fsBase = fs
  /-- The low half of XMM15 is zero. -/
  low : t.regs 46 = 0
  /-- The high half of XMM15 is zero. -/
  high : t.regs 47 = 0
  /-- The constructor reloaded the selected scriptSig length. -/
  sigLen : t.regs 1 = len
  /-- The loop reached index two. -/
  size : t.regs 3 = 2
  /-- The constructor reloaded the two-element array pointer. -/
  base : t.regs 11 = pair
  /-- The engine occupies a fresh aligned allocation. -/
  engine : Allocated p live sp vm 440
  /-- The array occupies distinct storage. -/
  array : Allocated p (withObject live vm 440) sp pair 48
  /-- The engine retains the original field stores and zeros. -/
  initialized : Initialized t.mem vm r
  /-- The unlocking script belongs to the selected input. -/
  unlocking : SliceAt t.mem pair script len cap
  /-- The locking script is the one supplied by the caller. -/
  locking : SliceAt t.mem (pair + 24) (r 0) (r 3) (r 1)
  /-- The local array slot points to the two headers. -/
  pairSlot : readLE t.mem (sp + 176) 8 = pair
  /-- The local engine slot still refers to the initialized object. -/
  vmSlot : readLE t.mem (sp + 184) 8 = vm
  /-- The constructor retained its argument spills. -/
  saved : Spills m t.mem sp r script len cap
  /-- Live reads beyond the frame are unchanged since entry. -/
  kept : Preserved live sp 296 m t.mem

/-- Both scripts have parsed and the constructor has reloaded the
array base, unlocking length and engine data for assignment. -/
def ParsedWith (model : Memory → Prop) (p : Permissions) (live : Word → Prop)
    (sp fs vm pair : Word) (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) :
    Prop :=
  t.pc = btcdAMD64NewEngineBase + 1316 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 192 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 1 = len ∧ t.regs 3 = 2 ∧ t.regs 11 = pair ∧
  PairData model p live sp vm pair m r script len cap t.mem

/-- The two linked parser calls preserve both headers and every
engine property retained across each call. The constructor then
reaches the script assignment with that property intact. -/
theorem AtLoopWith.parsePair {s : State} {record : Bool} {model : Memory → Prop}
    (env : Setup p live sp m)
    (free : StackClearAt record live sp)
    (retain : ∀ {cursor i heap out}, AfterParseAt record sp cursor i heap out →
      model heap → model out)
    (array : ClearAt record sp pair 48)
    (first : ParseStep record p live m sp r script cap sig)
    (second : ParseStep record p live m sp r (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (start : AtLoopWith model p live sp fs vm pair m r script (word sig.length) cap s) :
    CheckedArrives p s
      (ParsedWith model p live sp fs vm pair m r script (word sig.length) cap) := by
  obtain ⟨pc, rs, flags, heap, tls⟩ := s
  obtain ⟨addr, top, rbp, g, seg, low, high, ptr, idx, fresh, alloc, init, unlock, lock,
    pairSlot, vmSlot, saved, kept⟩ := start
  dsimp only at addr top rbp g seg low high ptr idx init unlock lock pairSlot vmSlot saved kept
  subst pc tls
  have read : UserSpan p.readable pair 48 := alloc.1.2.1
  have left : ClearAt record sp pair 24 := by
    have h := array.field (off := 0) (j := 24) (by decide)
    simpa using h
  have right : ClearAt record sp (pair + 24) 24 := array.field (by decide)
  obtain ⟨user, ⟨pc, cur, fl, mid, tls⟩, run, dest, stack, bp, thread, segment, lo, hi, _,
    next, inc, _, h⟩ :=
    first (i := 0) (f := flags) (fs := fs) kept sigOk
      (by simpa using read.field 0 24 (by decide)) left.clear.1 unlock saved pairSlot
      top rbp g low high ptr idx (by decide)
  dsimp only at dest stack bp thread segment lo hi next inc h
  subst pc tls
  have keep := h.preserved free kept
  have args := h.spills saved
  have slots := h.pointers pairSlot vmSlot
  have header := h.slice right lock
  obtain ⟨_, ⟨pc, cur', fl', out, tls⟩, run', dest', stack', bp', thread', segment', lo', hi',
    length, _, done, base, j⟩ :=
    second (i := 1) (f := fl) (fs := fs) keep pkOk (read.field 24 24 (by decide))
      right.clear.1 (by rw [← size]; exact header) args slots.1 stack bp thread lo hi next inc
      (by decide)
  dsimp only at dest' stack' bp' thread' segment' lo' hi' length done base j
  subst pc tls
  have final := j.preserved free keep
  have image := (env.after final).engine
  obtain ⟨_, t, tail, leave, regs, segment, mem⟩ :=
    exitParse (r := cur') (f := fl') (fs := fs) image.1 image.2.1 done
  have addresses := j.pointers slots.1 slots.2
  refine ⟨user, t, run.trans (run'.trans tail), leave, ?_, ?_, ?_, segment, ?_, ?_, ?_,
    ?_, ?_, fresh, alloc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | rw [regs] | rw [mem]
  exacts [stack', bp', thread', lo', hi', length, done, base,
    retain j (retain h init), j.slice left (h.slice left unlock),
    j.slice right header, addresses.1, addresses.2, j.spills args, final]

/-- Each linked parser call preserves both headers and the engine.
The constructor reaches the assignment after reading the two slices. -/
theorem AtLoop.parsePair {s : State} {record : Bool} (env : Setup p live sp m)
    (free : StackClearAt record live sp)
    (engine : ClearAt record sp vm 440) (array : ClearAt record sp pair 48)
    (first : ParseStep record p live m sp r script cap sig)
    (second : ParseStep record p live m sp r (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (start : AtLoop p live sp fs vm pair m r script (word sig.length) cap s) :
    CheckedArrives p s (Parsed p live sp fs vm pair m r script (word sig.length) cap) := by
  obtain ⟨addr, top, base, tg, seg, low, high, ptr, idx, fresh, alloc, init, unlock, lock,
    pairSlot, vmSlot, args, kept⟩ := start
  obtain ⟨user, t, path, dest, stack, bp, thread, segment, lo, hi, length, done, pairPtr,
    engine', array', init', unlock', lock', pairSlot', vmSlot', args', kept'⟩ :=
    AtLoopWith.parsePair (model := fun heap => Initialized heap vm r) env free
      (fun step h => step.engine engine h) array first second size sigOk pkOk
      (s := s) ⟨addr, top, base, tg, seg, low, high, ptr, idx, fresh, alloc, init,
        unlock, lock, pairSlot, vmSlot, args, kept⟩
  exact ⟨user, t, path, dest, stack, bp, thread, segment, lo, hi, length, done, pairPtr,
    engine', array', init', unlock', lock', pairSlot', vmSlot', args', kept'⟩

/-- If both scripts consist of width-one opcodes and fit the size
limit, the two parser calls reach the script assignment with the engine,
the array, the argument slots and the caller's link intact. -/
theorem AtLoop.parseBoth {s : State} (env : Setup p live sp m) (free : StackClear live sp)
    (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (first : Parsing p live m sp (r 14) script sig)
    (second : Parsing p live m sp (r 14) (r 0) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (start : AtLoop p live sp fs vm pair m r script (word sig.length) cap s) :
    CheckedArrives p s (Parsed p live sp fs vm pair m r script (word sig.length) cap) := by
  apply start.parsePair (record := false) env free engine array _ _ size sigOk pkOk
  · exact fun kept limit => first.step env kept limit
  · exact fun kept limit => second.step env kept limit

/-- Extending the final checked segment leaves both external calls and
their allocation evidence unchanged. -/
theorem ViaPair.append {s t : State} (path : ViaPair p live respond sp fs vm pair r f m s)
    (trace : CheckedTrace p s t) : ViaPair p live respond sp fs vm pair r f m t := by
  obtain ⟨u, first, entry, back, run, call, response, resumes, ptr, fresh, last⟩ := path
  exact ⟨u, first, entry, back, run, call, response, resumes, ptr, fresh, last.trans trace⟩

/-- From a nonempty pair with both scripts within the size limit,
all opcodes of width one, CLEANSTACK and SIGPUSHONLY off, locking
length other than 23, disabled barrier and enough stack, two fresh
allocations outside the reserved stack suffice to reach the script
assignment with the original headers intact. -/
theorem parseScripts {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false) (short : r 3 ≠ 23)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      Clear sp vm 440 ∧ Clear sp pair 48)
    (free : StackClear live sp)
    (first : Parsing p live m sp (r 14) e.script sig)
    (second : Parsing p live m sp (r 14) (r 0) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000) :
    ∃ vm pair t, ViaPair p live respond sp fs vm pair r f m t ∧
      Parsed p live sp fs vm pair m r e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, t, path, ready⟩ :=
    enterLoop env e nonempty clean push short stack lo hi guard room runtime
  obtain ⟨engine, array⟩ := apart vm pair t path
  obtain ⟨_, s, run, ok⟩ := ready.parseBoth env free engine array first second size sigOk pkOk
  exact ⟨vm, pair, s, path.append run, ok⟩

end BtcLean.Impl.ISA.X86.NewEngine
