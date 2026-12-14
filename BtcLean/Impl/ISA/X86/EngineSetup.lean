import BtcLean.Impl.ISA.X86.EngineObject
import BtcLean.Impl.ISA.X86.EnginePair
import BtcLean.Impl.ISA.RV64.EngineSetup

/-!
  # From the x86-64 constructor to the second object request

  The first allocation supplies storage, leaves the saved arguments
  in place and returns through the pushed link. The machine clears the
  engine and installs the fields from the caller before requesting space
  for the two script headers. With P2SH enabled, a 23-byte script
  needs live, readable bytes outside the frame for the template test.

  Checked claims:
  * The checked entry and continuation are joined by one typed allocation.
  * If P2SH is off or the template fails, the second call receives
    the linked script pair descriptor.
  * The engine pointer and incoming arguments remain on the stack.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.Verify.P2SH (matchesBytes)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {live : Word → Prop} {sp vm fs : Word}
  {r rs : Nat → Word} {f : Flags} {script len cap : Word} {respond : State → Option State}

/-- The constructor code, type descriptors, stack and live barrier
word required by the allocation prefix. -/
structure Setup (p : Permissions) (live : Word → Prop) (sp : Word) (m : Memory) : Prop where
  /-- The linked NewEngine body is executable. -/
  engine : Loaded live sp m btcdAMD64NewEngineBase btcdAMD64NewEngine
    (UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
  /-- The actual newobject entry is executable. -/
  allocator : Loaded live sp m btcdAMD64NewObjectBase btcdAMD64NewObject
    (UserSpan p.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size)
  /-- The runtime can read the engine type descriptor. -/
  engineType : Loaded live sp m btcdAMD64EngineTypeBase btcdAMD64EngineType
    (UserSpan p.readable btcdAMD64EngineTypeBase btcdAMD64EngineType.size)
  /-- The runtime can read the script array type descriptor. -/
  pairType : Loaded live sp m btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType
    (UserSpan p.readable btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType.size)
  /-- The write barrier flag is readable. -/
  flag : UserSpan p.readable btcdAMD64Barrier 4
  /-- The flag stays live across allocation. -/
  protectedFlag : Span live btcdAMD64Barrier 4
  /-- The constructor frame misses the barrier word. -/
  separate : DisjointRead sp 296 btcdAMD64Barrier 4
  /-- The write barrier is off. -/
  disabled : readLE m btcdAMD64Barrier 4 = 0
  /-- The live part of the frame is preserved by allocation. -/
  frame : LiveFrame live sp
  /-- All constructor slots are readable. -/
  read : UserSpan p.readable sp 296
  /-- All constructor slots are writable. -/
  write : UserSpan p.writable sp 296

/-- The same environment applies after stores and external calls that
preserve the caller's live reads outside the frame. -/
theorem Setup.after (h : Setup p live sp m) (kept : Preserved live sp 296 m heap) :
    Setup p live sp heap :=
  ⟨h.engine.after kept, h.allocator.after kept, h.engineType.after kept,
    h.pairType.after kept, h.flag, h.protectedFlag, h.separate,
    (kept _ _ h.protectedFlag h.separate).trans h.disabled, h.frame, h.read, h.write⟩

/-- The engine contains exactly its cleared and initialized bytes. -/
def Initialized (m : Memory) (vm : Word) (r : Nat → Word) : Prop :=
  ∃ before, ∀ (off : Word) (n : Nat), off.toNat + n ≤ 440 →
    readLE m (vm + off) n = readLE (fields (storeLE 440 before vm 0) vm r) (vm + off) n

/-- The second object request retains all the saved arguments, the
initialized engine and its pointer, and the live external memory. -/
def AtPair (p : Permissions) (live : Word → Prop) (sp fs vm : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop :=
  ObjectCall p sp (r 14) fs (btcdAMD64NewEngineBase + 824) btcdAMD64ScriptPairTypeBase
    btcdAMD64ScriptPairType 48 t ∧ Allocated p live sp vm 440 ∧ Initialized t.mem vm r ∧
  readLE t.mem (sp + 184) 8 = vm ∧ Spills m t.mem sp r script len cap ∧
  Preserved live sp 296 m t.mem

private theorem atPair {before : Memory} {t : State}
    (env : Setup p live sp m) (fresh : Allocated p live sp vm 440)
    (prev : Preserved live sp 296 m heap)
    (init : heap = fields (storeLE 440 before vm 0) vm r)
    (saved : Spills m heap sp r script len cap) (req : PairRequest heap sp vm (r 14) fs t) :
    AtPair p live sp fs vm m r script len cap t := by
  have localWrite := req.framed
  have kept := prev.trans (Core.Heap.of_framed localWrite)
  have ready := env.after kept
  have size := req.size ready.pairType.1
  obtain ⟨slot, link, args⟩ := req.saved saved
  obtain ⟨pc, stack, bp, thread, tls, lo, hi, typ, _⟩ := req
  have read : UserSpan p.readable sp 8 := by simpa using env.read.field 0 8 (by decide)
  refine ⟨⟨pc, stack, bp, thread, tls, lo, hi, read, link, typ, ready.allocator.1,
    ready.allocator.2.1, ready.pairType.1, ready.pairType.2.1, size⟩,
    fresh, ⟨before, ?_⟩, slot, args, kept⟩
  intro off n fits
  rw [← init]
  exact localWrite _ _ (by simpa using fresh.2.2.2.flip.field off.toNat n fits)

/-- Entry bytes needed only when P2SH is enabled and the locking
script has the candidate length. -/
def OutsideHash (p : Permissions) (live : Word → Prop) (m : Memory) (sp : Word)
    (r : Nat → Word) : Prop :=
  (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true → r 3 = 23 →
    UserSpan p.readable (r 0) 23 ∧ Span live (r 0) 23 ∧ DisjointRead sp 296 (r 0) 23 ∧
    matchesBytes m (r 0) = false

/-- Saving the engine pointer preserves both the locking script
and the initialized flags for the P2SH check. -/
theorem OutsideHash.saved (h : OutsideHash p live m sp r)
    (kept : Preserved live sp 296 m heap) (away : DisjointRead vm 440 sp 296)
    (args : Spills m heap sp r script len cap)
    (flags : (readLE heap (vm + 0) 4).truncate 32 = (r 8).truncate 32) :
    NoHash p (storeLE 8 heap (sp + 184#64) vm) sp vm := by
  have frame : Framed heap (storeLE 8 heap (sp + 184#64) vm) sp 296 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have current := kept.trans (Core.Heap.of_framed frame)
  have flag : DisjointRead sp 296 vm 4 := by
    simpa using away.flip.field 0 4 (by decide)
  intro enabled length
  erw [BitVec.add_zero] at flags
  rw [frame _ _ flag, flags] at enabled
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)] at length
  obtain ⟨read, protectedBytes, apart, miss⟩ := h enabled (args.pkLength.symm.trans length)
  dsimp only
  have pk : readLE heap (sp + 224#64) 8 = r 0 := args.pk
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), pk]
  refine ⟨read, ?_⟩
  have same (off : Word) (h : off.toNat + 1 ≤ 23) :
      readLE (storeLE 8 heap (sp + 184#64) vm) (r 0 + off) 1 = readLE m (r 0 + off) 1 :=
    current _ _ (by simpa using protectedBytes.field off.toNat 1 h)
      (by simpa using apart.field off.toNat 1 h)
  have first := same 0 (by decide)
  erw [BitVec.add_zero] at first
  rw [matchesBytes, first, same 1 (by decide), same 22 (by decide)]
  exact miss

/-- The first typed allocation and the initialization stores
leave the constructor poised at its policy checks. -/
def BeforeChecks (p : Permissions) (live : Word → Prop) (sp fs vm : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop :=
  t.pc = btcdAMD64NewEngineBase + 418 ∧ t.regs 1 = vm ∧
  t.regs 2 = ((r 8).truncate 32).zeroExtend 64 ∧ t.regs 4 = sp + 8 ∧
  t.regs 5 = sp + 192 ∧ t.regs 14 = r 14 ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.fsBase = fs ∧ Allocated p live sp vm 440 ∧
  (∃ before, t.mem = fields (storeLE 440 before vm 0) vm r) ∧
  Spills m t.mem sp r script len cap ∧ Preserved live sp 296 m t.mem

/-- Appending a checked trace after the resumed call preserves the
same typed allocation and external response. -/
theorem ViaObject.append {g link typ : Word} {desc : Array (BitVec 8)} {n : Nat}
    {s t u : State} (run : ViaObject p live respond sp g fs link typ desc n vm s t)
    (tail : CheckedTrace p t u) : ViaObject p live respond sp g fs link typ desc n vm s u := by
  obtain ⟨a, b, path, req, answer, back, ptr, fresh, steps⟩ := run
  exact ⟨a, b, path, req, answer, back, ptr, fresh, steps.trans tail⟩

private theorem afterAllocation (env : Setup p live sp m) (start : Preserved live sp 296 m heap)
    (fresh : Allocated p live sp (rs 0) 440)
    (saved : Spills m heap sp r script len cap)
    (top : rs 4 = sp + 8) (base : rs 5 = sp + 192) (g : rs 14 = r 14)
    (lo : rs 46 = 0) (hi : rs 47 = 0) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 261, rs, f, heap, fs⟩
      (BeforeChecks p live sp fs (rs 0) m r script len cap) := by
  have loaded := env.after start
  have safe := fresh.apart env.engine.2.2.1
  obtain ⟨user, ⟨pc, regs, flags, out, tls⟩, path, dest, dst, stack, bp, thread, low, high,
    segment, mem⟩ := clearEngine (r := rs) (fs := fs) (f := f)
      loaded.engine.1 loaded.engine.2.1 safe fresh.2.1 lo hi
  dsimp only at dest dst stack bp thread low high segment mem
  subst pc tls out
  have zero : Framed heap (storeLE 440 heap (rs 0) 0) (rs 0) 440 :=
    fun _ _ sep => sep.read_store _ _
  have kept := fresh.preserved start zero
  have cleared := env.after kept
  have original := saved.afterEngine fresh.2.2.2 zero
  obtain ⟨_, ⟨pc, current, f', out, tls⟩, run, addr, ptr, flagWord, rsp, base', tg, low', high',
    segment, eq⟩ :=
    install (f := flags) (fs := fs) cleared.engine.1 cleared.engine.2.1 safe fresh.2.2.2
      (fresh.apart env.protectedFlag) env.flag cleared.disabled env.read fresh.2.1 original
      (stack.trans top) dst
  dsimp only at addr ptr flagWord rsp base' tg low' high' segment eq
  subst pc tls out
  have written := fields_framed (storeLE 440 heap (rs 0) 0) (rs 0) r
  have next := fresh.preserved kept written
  exact ⟨user, _, path.trans run, rfl, ptr, flagWord, rsp, base'.trans (bp.trans base),
    tg.trans (thread.trans g), low'.trans low, high'.trans high, rfl, fresh, ⟨heap, rfl⟩,
    original.afterEngine fresh.2.2.2 written, next⟩

/-- A nonempty script pair reaches the CLEANSTACK test after one
successful engine allocation, with all arguments and live data intact. -/
theorem prepareChecks {i count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len)
    (nonempty : word len ≠ 0 ∨ r 3 ≠ 0)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (runtime : ObjectRuntime p live respond ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ sp (r 14) fs
      (btcdAMD64NewEngineBase + 261) btcdAMD64EngineTypeBase btcdAMD64EngineType 440) :
    ∃ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t ∧
      BeforeChecks p live sp fs vm m r e.script (word len) e.cap t := by
  obtain ⟨_, s, path, req⟩ := requestEngine (f := f) (fs := fs)
    env.engine.1 env.engine.2.1 env.engine.2.2.2 env.write e nonempty stack guard room
  have slot : UserSpan p.readable sp 8 := by simpa using env.read.field 0 8 (by decide)
  have call := req.call env.allocator.1 env.allocator.2.1 env.allocator.2.2.2
    env.engineType.1 env.engineType.2.1 env.engineType.2.2.2 slot lo hi
  obtain ⟨⟨pc, rs, flags, out, tls⟩, answer, resumeCall, fresh⟩ := runtime s path call
  obtain ⟨_, rsp, bp, tg, segment, low, high, _, frame, link, saved⟩ := req
  have dest : pc = btcdAMD64NewEngineBase + 261 := by
    rw [BitVec.add_zero] at link
    exact resumeCall.1.trans (by rw [rsp]; exact link)
  have base : tls = fs := resumeCall.2.2.2.2.1.trans segment
  subst pc tls
  have ⟨_, top, base, thread, _, low', high', keep⟩ := resumeCall
  have prior : Preserved live sp 296 m out := (Core.Heap.of_framed frame).respond keep
  obtain ⟨_, t, run, result⟩ := afterAllocation (rs := rs) (f := flags) (fs := fs)
    env prior fresh (saved.afterCall env.frame keep)
    (top.trans (by rw [rsp])) (base.trans bp) (thread.trans tg)
    (low'.trans (low.trans lo)) (high'.trans (high.trans hi))
  exact ⟨rs 0, t, ⟨s, _, path, call, answer, resumeCall, rfl, fresh, run⟩, result⟩

/-- With sufficient stack, a disabled write barrier, CLEANSTACK and
SIGPUSHONLY off, any nonempty script pair outside the active P2SH
path reaches the second allocation after one successful request for
the engine. The saved arguments and the initialized engine survive. -/
theorem requestScriptsUnlessHash {i count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len)
    (nonempty : word len ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (outside : OutsideHash p live m sp r)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (runtime : ObjectRuntime p live respond ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ sp (r 14) fs
      (btcdAMD64NewEngineBase + 261) btcdAMD64EngineTypeBase btcdAMD64EngineType 440) :
    ∃ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t ∧
      AtPair p live sp fs vm m r e.script (word len) e.cap t := by
  obtain ⟨vm, ⟨pc, current, flags, heap, tls⟩, path, addr, ptr, flagWord, rsp, bp, tg, low, high,
    segment, fresh, ⟨before, init⟩, args, next⟩ :=
    prepareChecks env e nonempty stack lo hi guard room runtime
  dsimp only at addr ptr flagWord rsp bp tg low high segment init args next
  subst pc tls heap
  have setup := env.after next
  have readable : UserSpan p.readable vm 4 := by
    have space : UserSpan p.readable vm 440 := fresh.1.2.1
    simpa using space.field 0 4 (by decide)
  have pair : CheckedArrives p
      ⟨btcdAMD64NewEngineBase + 418, current, flags, fields (storeLE 440 before vm 0) vm r, fs⟩
      (PairRequest (fields (storeLE 440 before vm 0) vm r) sp vm (current 14) fs) := by
    by_cases len23 : r 3 = 23
    · exact requestPairUnlessHash setup.engine.1 setup.engine.2.1 setup.engine.2.2.2
        env.write env.read readable rsp bp ptr
        low high (by rw [flagWord]; exact clean)
        (by rw [flagWord]; exact push) (outside.saved next fresh.2.2.2 args (fields_flags ..))
    exact requestPair setup.engine.1 setup.engine.2.1 setup.engine.2.2.2
      env.write env.read readable rsp bp ptr
      low high (by rw [flagWord]; exact clean)
      (by rw [flagWord]; exact push) (fun eq => len23 (args.pkLength.symm.trans eq))
  obtain ⟨_, t, tail, req⟩ := pair
  rw [tg] at req
  exact ⟨vm, t, path.append tail, atPair env fresh next rfl args req⟩

/-- With sufficient stack, a disabled write barrier, CLEANSTACK and
SIGPUSHONLY off and a locking script length other than 23, any nonempty
script pair reaches the second allocation after one successful request
for the engine. The saved arguments and the initialized engine survive. -/
theorem requestScripts {i count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len)
    (nonempty : word len ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false) (short : r 3 ≠ 23)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (runtime : ObjectRuntime p live respond ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ sp (r 14) fs
      (btcdAMD64NewEngineBase + 261) btcdAMD64EngineTypeBase btcdAMD64EngineType 440) :
    ∃ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t ∧
      AtPair p live sp fs vm m r e.script (word len) e.cap t := by
  exact requestScriptsUnlessHash env e nonempty clean push (fun _ eq => (short eq).elim)
    stack lo hi guard room runtime

end BtcLean.Impl.ISA.X86.NewEngine
