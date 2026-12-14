import BtcLean.Impl.ISA.X86.EngineParseInput
import BtcLean.Impl.ISA.X86.EngineWidthOne

/-!
  # Successful x86-64 NewEngine return for complete scripts

  The constructor parses the selected scriptSig and the supplied
  scriptPubKey before allocating the two execution stacks. Both
  scripts may contain arbitrary direct and length-prefixed pushes.
  A 23-byte scriptPubKey is covered when P2SH is disabled or its
  bytes fail the independent Script template.

  Checked claims:
  * The common prefix reaches the alternate stack request before
    the constructor checks WITNESS.
  * Under the stated flag, length, memory and allocation conditions,
    two complete scripts give a checked constructor return with a
    nonnil engine, fresh tokenizer and empty stacks.
  * A width-one pair needs only its original parser access and
    separation even at the 23-byte boundary.
  * The four typed allocations are the only external transitions.
    The interpreter can still reject the constructed spend.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (roots)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs vm pair script len cap main alt : Word} {s : State}
  {f : Flags}
  {sig pk : List UInt8}

private theorem outsideHashOfBytes
    (read : ∀ i (hi : i < pk.length), Next.LookupAccess p (r 0) pk.length pk[i])
    (backing : Span live (r 0) pk.length) (away : DisjointRead sp 296 (r 0) pk.length)
    (bytes : ∀ i (hi : i < pk.length), m (r 0 + word i) = pk[i].toBitVec)
    (size : r 3 = word pk.length) (limit : pk.length ≤ 10000)
    (skip : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = false ∨
      Script.isPayToScriptHash pk = false) : OutsideHash p live m sp r := by
  intro enabled candidate
  have len : pk.length = 23 := by
    have eq := congrArg BitVec.toNat (size.symm.trans candidate)
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pk.length < 2 ^ 64)] at eq
    exact eq
  have access := (read 0 (by omega)).2.2.1
  rw [len] at access backing away
  exact ⟨access, backing, away, (RV64.Verify.P2SH.matches_of_bytes bytes len).trans
    (skip.resolve_left (by rw [enabled]; decide))⟩

/-- A complete locking script of candidate length supplies the
access permissions and live bytes for the inlined hash test. -/
theorem ParseInput.outsideHash (ctx : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (limit : pk.length ≤ 10000)
    (skip : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = false ∨
      Script.isPayToScriptHash pk = false) : OutsideHash p live m sp r :=
  outsideHashOfBytes ctx.access.lookup ctx.backing ctx.outside.1 ctx.contents size limit skip

/-- When the inline hash test is skipped or fails, the constructor
parses both scripts, assigns the array and installs the main stack.
This prefix is independent of WITNESS. -/
theorem requestAltUnlessHash {record : Bool} {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (outside : OutsideHash p live m sp r)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      ClearAt record sp vm 440 ∧ ClearAt record sp pair 48)
    (free : StackClearAt record live sp)
    (first : ParseStep record p live m sp r e.script e.cap sig)
    (second : ParseStep record p live m sp r (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false) :
    ∃ vm pair main u v, ViaPair p live respond sp fs vm pair r f m u ∧
      ViaStack p (roots live vm pair) respond sp (r 14) fs
        (btcdAMD64NewEngineBase + 1447) 1003 main u v ∧
      AtAlt p live sp fs vm pair m r e.script (word sig.length) e.cap main v := by
  have start : ∃ vm pair s, ViaPair p live respond sp fs vm pair r f m s ∧
      AtLoop p live sp fs vm pair m r e.script (word sig.length) e.cap s := by
    by_cases candidate : r 3 = 23
    · obtain ⟨vm, t, path, first⟩ := requestScriptsUnlessHash env e nonempty clean push
        outside stack lo hi guard room runtime.1
      obtain ⟨pair, u, run, ready⟩ := first.toLoop env (runtime.2 vm t path)
      exact ⟨vm, pair, u, ⟨t, path, run⟩, ready⟩
    exact enterLoop env e nonempty clean push candidate stack lo hi guard room runtime
  obtain ⟨vm, pair, s, pairPath, ready⟩ := start
  obtain ⟨engine, array⟩ := apart vm pair s pairPath
  obtain ⟨_, t, steps, parsed⟩ := ready.parsePair env free engine array
    first second size sigOk pkOk
  obtain ⟨_, u, trace, atMain⟩ := parsed.toMain env support minimal
  have objects := pairPath.append (steps.trans trace)
  obtain ⟨main, v, firstStack, atAlt⟩ := atMain.toAlt env support (allocations vm pair u objects).1
  exact ⟨vm, pair, main, u, v, objects, firstStack, atAlt⟩

private theorem returnUnlessHash {record : Bool} {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (outside : OutsideHash p live m sp r)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      ClearAt record sp vm 440 ∧ ClearAt record sp pair 48)
    (free : StackClearAt record live sp)
    (first : ParseStep record p live m sp r e.script e.cap sig)
    (second : ParseStep record p live m sp r (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false)
    (src : Transaction p live sp (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    ∃ vm pair main alt t, Returned p live respond sp fs vm pair main alt r f m
      e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, main, u, v, objects, firstStack, atAlt⟩ :=
    requestAltUnlessHash env e nonempty clean push outside stack lo hi guard room runtime apart
      free first second size sigOk pkOk support allocations minimal
  have next := (allocations vm pair u objects).2
  obtain ⟨alt, w, secondStack, start⟩ := atAlt.toTokenizer env witness (next main v firstStack)
  have path : ViaStacks p live respond sp fs vm pair main alt r f m w :=
    ⟨u, v, objects, firstStack, secondStack⟩
  obtain ⟨_, u, run, copy⟩ := start.initialize env
  obtain ⟨_, v, stores, done⟩ := copy.finish env src
  obtain ⟨before, out, tail, ret, last, ok⟩ := done.finish env stack canonical
  exact ⟨vm, pair, main, alt, out, before, path.append (run.trans (stores.trans tail)),
    ret, last, ok⟩

/-- Two complete bounded scripts with a nonempty pair return a
fresh engine when P2SH is off or the locking bytes fail the hash
template. This includes all 23-byte nonmatches. CLEANSTACK,
SIGPUSHONLY, MINIMALDATA, WITNESS and the write barrier are off.
The four allocations must supply fresh storage and preserve live
memory. -/
theorem returns_unlessHash {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (skip : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = false ∨
      Script.isPayToScriptHash pk = false)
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
      e.script (word sig.length) e.cap t :=
  returnUnlessHash (record := true) env e nonempty clean push (second.outsideHash size pkOk skip)
    stack lo hi guard room runtime apart free (first.step image env) (second.step image env)
    size sigOk pkOk support allocations minimal witness src canonical

/-- When P2SH is disabled or the locking script fails the template,
two bounded width-one scripts with a nonempty pair return a checked
engine and nil error. This includes 23-byte locking scripts and uses
the width-one parser's original memory and allocation conditions. -/
theorem returns_widthOneUnlessHash {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (skip : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = false ∨
      Script.isPayToScriptHash pk = false)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      Clear sp vm 440 ∧ Clear sp pair 48)
    (free : StackClear live sp)
    (first : Parsing p live m sp (r 14) e.script sig)
    (second : Parsing p live m sp (r 14) (r 0) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false)
    (src : Transaction p live sp (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    ∃ vm pair main alt t, Returned p live respond sp fs vm pair main alt r f m
      e.script (word sig.length) e.cap t := by
  have outside := outsideHashOfBytes second.access.lookup second.backing second.outside.1
    second.contents size pkOk skip
  apply returnUnlessHash (record := false) env e nonempty clean push outside stack lo hi guard room
    runtime apart free _ _ size sigOk pkOk support allocations minimal witness src canonical
  · exact fun kept limit => first.step env kept limit
  · exact fun kept limit => second.step env kept limit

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
  have len : pk.length ≠ 23 := by
    intro eq
    apply short
    rw [size, eq]
    rfl
  exact returns_unlessHash env e nonempty clean push
    (.inr (by simp [Script.isPayToScriptHash, len])) stack lo hi guard room runtime apart free
    image first second size sigOk pkOk support allocations minimal witness src canonical

end BtcLean.Impl.ISA.X86.NewEngine
