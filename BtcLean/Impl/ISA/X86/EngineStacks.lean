import BtcLean.Impl.ISA.X86.EngineStackInit

/-!
  # x86-64 stack initialization from constructor entry

  The four external transitions are two object allocations and
  two stack allocations. Each has a concrete link, type and size.
  The trace includes both checked parser calls before the stacks
  are requested.

  Checked claims:
  * The machine holds the two parsed scripts and separate empty
    stack headers with capacities 1003 and 1000.
  * The constructor reaches the tokenizer setup from entry on the
    stated width-one path with disabled barrier and WITNESS off.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (assigned stackStores roots withObject SliceAt)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs vm pair script len cap main alt : Word} {s : State}
  {f : Flags}
  {sig pk : List UInt8}

/-- The byte model determines both stack headers, the script slice
and the initial script index. -/
theorem stacksModel_headers (vm pair len : Word) (r : Nat → Word) (main alt : Word) :
    let heap := stacksModel vm pair len r main alt
    SliceAt heap (vm + 128) pair 2 2 ∧
    readLE heap (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
    SliceAt heap (vm + 288) main 0 1003 ∧ SliceAt heap (vm + 320) alt 0 1000 := by
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, stacksModel, mainModel,
    stackStores, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight]
  unfold scriptsModel assigned
  split <;> simp (disch := decide) only [BitVec.ofNat_eq_ofNat,
    DisjointRead.read_field, Scan.read_eight, fields]
  all_goals
    rename_i test
    simpa [readLE] using test

/-- Both stack headers and the script index follow from the model of
the actual stores inside the engine. -/
theorem AtTokenizer.headers (h : AtTokenizer p live sp fs vm pair m r script len cap main alt s) :
    SliceAt s.mem (vm + 128) pair 2 2 ∧
    readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
    SliceAt s.mem (vm + 288) main 0 1003 ∧ SliceAt s.mem (vm + 320) alt 0 1000 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, data⟩ := h
  have bytes := data.bytes
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, bytes.read]
  simpa only [SliceAt, BitVec.add_assoc] using stacksModel_headers vm pair len r main alt

/-- The two allocation requests for stack storage are covered after
the two prior object allocations. The main stack joins the live set
for the alternate stack request. -/
def StackAllocations (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) : Prop :=
  ∀ vm pair u, ViaPair p live respond sp fs vm pair r f m u →
    StackRuntime p (roots live vm pair) respond u sp (r 14) fs
      (btcdAMD64NewEngineBase + 1447) 1003 ∧
    ∀ main v, ViaStack p (roots live vm pair) respond sp (r 14) fs
      (btcdAMD64NewEngineBase + 1447) 1003 main u v →
      StackRuntime p (withObject (roots live vm pair) main (24 * 1003)) respond v sp (r 14) fs
        (btcdAMD64NewEngineBase + 1531) 1000

/-- A finite path from entry through both allocator calls of each
kind. Each gap between runtime responses is permission checked. -/
def ViaStacks (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs vm pair main alt : Word) (r : Nat → Word) (f : Flags) (m : Memory) (s : State) : Prop :=
  ∃ u v, ViaPair p live respond sp fs vm pair r f m u ∧
    ViaStack p (roots live vm pair) respond sp (r 14) fs
      (btcdAMD64NewEngineBase + 1447) 1003 main u v ∧
    ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 14) fs
      (btcdAMD64NewEngineBase + 1531) 1000 alt v s

/-- The four allocation responses remain the only external steps
when followed by another checked segment of the constructor. -/
theorem ViaStacks.append {t : State}
    (path : ViaStacks p live respond sp fs vm pair main alt r f m s)
    (run : CheckedTrace p s t) : ViaStacks p live respond sp fs vm pair main alt r f m t := by
  obtain ⟨u, v, objects, first, req, ret, trace, call, reply, back, ptr, storage, tail⟩ := path
  exact ⟨u, v, objects, first, req, ret, trace, call, reply, back, ptr, storage, tail.trans run⟩

/-- For the nonempty bounded width-one path with locking length other
than 23, disabled barrier, sufficient stack and CLEANSTACK, SIGPUSHONLY,
MINIMALDATA and WITNESS off, four successful allocations suffice to
reach tokenizer initialization with both empty stacks installed. -/
theorem initStacks {i count : Nat} (env : Setup p live sp m)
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
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false) :
    ∃ vm pair main alt t, ViaStacks p live respond sp fs vm pair main alt r f m t ∧
      AtTokenizer p live sp fs vm pair m r e.script (word sig.length) e.cap main alt t := by
  obtain ⟨vm, pair, t, path, parsed⟩ := parseScripts env e nonempty clean push short stack
    lo hi guard room runtime apart free first second size sigOk pkOk
  obtain ⟨_, u, trace, ready⟩ := parsed.toMain env support minimal
  have objects := path.append trace
  obtain ⟨start, next⟩ := allocations vm pair u objects
  obtain ⟨main, v, run, allocated⟩ := ready.toAlt env support start
  obtain ⟨alt, out, tail, result⟩ := allocated.toTokenizer env witness (next main v run)
  exact ⟨vm, pair, main, alt, out, ⟨u, v, objects, run, tail⟩, result⟩

end BtcLean.Impl.ISA.X86.NewEngine
