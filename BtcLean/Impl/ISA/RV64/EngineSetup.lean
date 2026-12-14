import BtcLean.Impl.ISA.RV64.EngineObject

/-!
  # The first two allocations in the RV64 Go constructor

  The constructor checks the input and spills the arguments. After
  one typed allocation it clears and initializes the engine and asks
  for the two script headers. The allocator has no Script obligations.

  Checked claims:
  * The recorded images, barrier flag and live reads survive initialization.
  * With either length nonzero, the barrier disabled, CLEANSTACK
    and SIGPUSHONLY off, the constructor reaches the second allocation
    when P2SH is disabled or the locking script fails its template.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {live : Word → Prop} {sp vm : Word}
  {r rs : Nat → Word} {base : Word} {code : Array (BitVec 8)}
  {script len cap : Word} {respond : State → Option State}

/-- A loaded symbol is live, outside the stack, and has the indicated
permissions. Code requires aligned execution and data requires reads. -/
def Loaded (live : Word → Prop) (sp : Word) (m : Memory) (base : Word)
    (code : Array (BitVec 8)) (access : Prop) : Prop :=
  Mapped base code m ∧ access ∧ Span live base code.size ∧ DisjointRead sp 296 base code.size

/-- The symbol remains loaded when the constructor preserves the live
bytes outside its frame. -/
theorem Loaded.after {access : Prop} (h : Loaded live sp m base code access)
    (kept : Preserved live sp 296 m heap) : Loaded live sp heap base code access :=
  ⟨kept.mapped h.2.2.1 h.2.2.2 h.1, h.2⟩

/-- The constructor code, type descriptors, stack and live barrier
word required by the allocation prefix. -/
structure Setup (p : Permissions) (live : Word → Prop) (sp : Word) (m : Memory) : Prop where
  /-- The linked NewEngine body is executable. -/
  engine : Loaded live sp m btcdRV64NewEngineBase btcdRV64NewEngine
    (TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
  /-- The linker trampoline is executable. -/
  jump : Loaded live sp m btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline
    (TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
  /-- The actual newobject entry is executable. -/
  allocator : Loaded live sp m btcdRV64NewObjectBase btcdRV64NewObject
    (TextAccess p btcdRV64NewObjectBase btcdRV64NewObject.size)
  /-- The runtime can read the engine type descriptor. -/
  engineType : Loaded live sp m btcdRV64EngineTypeBase btcdRV64EngineType
    (Span p.readable btcdRV64EngineTypeBase btcdRV64EngineType.size)
  /-- The runtime can read the script array type descriptor. -/
  pairType : Loaded live sp m btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType
    (Span p.readable btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType.size)
  /-- The write barrier flag is readable. -/
  flag : DataAccess p.readable btcdRV64Barrier 4
  /-- The flag stays live across allocation. -/
  protectedFlag : Span live btcdRV64Barrier 4
  /-- The constructor frame misses the barrier word. -/
  separate : DisjointRead sp 296 btcdRV64Barrier 4
  /-- The write barrier is off. -/
  disabled : readLE m btcdRV64Barrier 4 = 0
  /-- The live part of the frame is preserved by allocation. -/
  frame : LiveFrame live sp
  /-- All constructor slots are readable. -/
  read : Span p.readable sp 296
  /-- All constructor slots are writable. -/
  write : Span p.writable sp 296
  /-- The stack is aligned for word spills. -/
  aligned : sp.toNat % 8 = 0

/-- The same environment applies after stores and external calls that
preserve the caller's live reads outside the frame. -/
theorem Setup.after (h : Setup p live sp m) (kept : Preserved live sp 296 m heap) :
    Setup p live sp heap :=
  ⟨h.engine.after kept, h.jump.after kept, h.allocator.after kept, h.engineType.after kept,
    h.pairType.after kept, h.flag, h.protectedFlag, h.separate,
    (kept _ _ h.protectedFlag h.separate).trans h.disabled, h.frame, h.read, h.write, h.aligned⟩

/-- The engine contains exactly its cleared and initialized bytes. -/
def Initialized (m : Memory) (vm : Word) (r : Nat → Word) : Prop :=
  ∃ before, ∀ (off : Word) (n : Nat), off.toNat + n ≤ 440 →
    readLE m (vm + off) n = readLE (fields (storeLE 440 before vm 0) vm r) (vm + off) n

/-- The second allocation sees the 48-byte script pair type, a live
initialized engine and all the original arguments. -/
def AtPair (p : Permissions) (live : Word → Prop) (sp vm : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop :=
  ObjectCall p sp (r 27) (btcdRV64NewEngineBase + 682) btcdRV64ScriptPairTypeBase
    btcdRV64ScriptPairType 48 t ∧ Allocated p live sp vm 440 ∧ Initialized t.mem vm r ∧
  readLE t.mem (sp + 192) 8 = vm ∧ Spills t.mem sp r script len cap ∧
  Preserved live sp 296 m t.mem

private theorem atPair {before : Memory} {t : State}
    (env : Setup p live sp m) (fresh : Allocated p live sp vm 440)
    (prev : Preserved live sp 296 m heap)
    (init : heap = fields (storeLE 440 before vm 0) vm r)
    (saved : Spills heap sp r script len cap) (req : PairRequest heap sp vm (r 27) t) :
    AtPair p live sp vm m r script len cap t := by
  have localWrite : Framed heap t.mem sp 296 := by
    rw [req.2.2.2.2.2]
    exact Framed.write (by decide) (fun _ _ _ => rfl)
  have kept := prev.trans (Core.Heap.of_framed localWrite)
  have ready := env.after kept
  have size := req.size ready.pairType.1
  obtain ⟨slot, args⟩ := req.saved saved
  obtain ⟨pc, link, stack, thread, typ, _⟩ := req
  refine ⟨⟨pc, link, stack, thread, typ, ready.allocator.1, ready.allocator.2.1,
    ready.pairType.1, ready.pairType.2.1, size⟩, fresh, ⟨before, ?_⟩, slot, args, kept⟩
  intro off n fits
  rw [← init]
  exact localWrite _ _ (by simpa using fresh.2.2.2.flip.field off.toNat n fits)

/-- Entry bytes needed only when P2SH is enabled and the locking
script has the candidate length. -/
def OutsideHash (p : Permissions) (live : Word → Prop) (m : Memory) (sp : Word)
    (r : Nat → Word) : Prop :=
  ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0 → r 11 = 23 →
    Span p.readable (r 10) 23 ∧ Span live (r 10) 23 ∧ DisjointRead sp 296 (r 10) 23 ∧
    Verify.P2SH.matchesBytes m (r 10) = false

/-- Installing the engine pointer preserves both the locking
script and the initialized flags on the active test path. -/
theorem OutsideHash.saved (h : OutsideHash p live m sp r)
    (kept : Preserved live sp 296 m heap) (away : DisjointRead vm 440 sp 296)
    (args : Spills heap sp r script len cap)
    (flags : readLE heap vm 4 = ((r 15).truncate 32).zeroExtend 64) :
    NoHash p (storeLE 8 heap (sp + 192) vm) sp vm := by
  have frame : Framed heap (storeLE 8 heap (sp + 192) vm) sp 296 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have current := kept.trans (Core.Heap.of_framed frame)
  have flag : DisjointRead sp 296 vm 4 := by
    simpa using away.flip.field 0 4 (by decide)
  intro enabled length
  rw [frame _ _ flag, flags] at enabled
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)] at length
  have size : r 11 = 23 := args.pkLength.symm.trans length
  obtain ⟨read, protectedBytes, apart, miss⟩ := h enabled size
  dsimp only
  have pk : readLE heap (sp + 208) 8 = r 10 := args.pk
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), pk]
  refine ⟨read, ?_⟩
  have first : readLE (storeLE 8 heap (sp + 192) vm) (r 10) 1 = readLE m (r 10) 1 :=
    current _ _ (by simpa using protectedBytes.field 0 1 (by decide))
      (by simpa using apart.field 0 1 (by decide))
  have same (off : Word) (h : off.toNat + 1 ≤ 23) :
      readLE (storeLE 8 heap (sp + 192) vm) (r 10 + off) 1 = readLE m (r 10 + off) 1 :=
    current _ _ (by simpa using protectedBytes.field off.toNat 1 h)
      (by simpa using apart.field off.toNat 1 h)
  rw [Verify.P2SH.matchesBytes, first, same 1 (by decide), same 22 (by decide)]
  exact miss

/-- The first allocation and initialization leave the engine ready
for the policy checks with the original flags and slice arguments. -/
def BeforeChecks (p : Permissions) (live : Word → Prop) (sp vm : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop :=
  t.pc = btcdRV64NewEngineBase + 374 ∧ t.regs 5 = vm ∧
  t.regs 6 = ((r 15).truncate 32).zeroExtend 64 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
  Allocated p live sp vm 440 ∧ (∃ before, t.mem = fields (storeLE 440 before vm 0) vm r) ∧
  Spills t.mem sp r script len cap ∧ Preserved live sp 296 m t.mem

/-- Appending a checked trace after the resumed call preserves the
same typed allocation and external response. -/
theorem ViaObject.append {g link typ : Word} {desc : Array (BitVec 8)} {n : Nat}
    {s t u : State} (run : ViaObject p live respond sp g link typ desc n vm s t)
    (tail : CheckedTrace p t u) : ViaObject p live respond sp g link typ desc n vm s u := by
  obtain ⟨a, b, path, req, answer, back, ptr, fresh, steps⟩ := run
  exact ⟨a, b, path, req, answer, back, ptr, fresh, steps.trans tail⟩

private theorem afterAllocation (env : Setup p live sp m) (start : Preserved live sp 296 m heap)
    (fresh : Allocated p live sp (rs 10) 440)
    (saved : Spills heap sp r script len cap) (top : rs 2 = sp) (g : rs 27 = r 27) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 226, rs, heap⟩
      (BeforeChecks p live sp (rs 10) m r script len cap) := by
  have loaded := env.after start
  have safe := fresh.apart env.engine.2.2.1
  obtain ⟨⟨pc, regs, out⟩, path, dest, dst, stack, thread, mem⟩ :=
    clearEngine (r := rs) loaded.engine.1 loaded.engine.2.1 safe fresh.2.1 fresh.2.2.1
  dsimp only at dest dst stack thread mem
  subst pc out
  have zero : Framed heap (storeLE 440 heap (rs 10) 0) (rs 10) 440 :=
    fun _ _ sep => sep.read_store _ _
  have kept := fresh.preserved start zero
  have cleared := env.after kept
  have original := saved.afterEngine fresh.2.2.2 zero
  obtain ⟨⟨pc, current, out⟩, run, addr, ptr, flags, rsp, tg, eq⟩ :=
    install cleared.engine.1 cleared.engine.2.1 safe fresh.2.2.2 (fresh.apart env.protectedFlag)
      env.flag cleared.disabled env.read env.aligned fresh.2.1 fresh.2.2.1 original
      (stack.trans top) dst
  dsimp only at addr ptr flags rsp tg eq
  subst pc out
  have written := fields_framed (storeLE 440 heap (rs 10) 0) (rs 10) r
  have next := fresh.preserved kept written
  have args := original.afterEngine fresh.2.2.2 written
  exact ⟨_, path.trans run, rfl, ptr, flags, rsp, tg.trans (thread.trans g), fresh,
    ⟨heap, rfl⟩, args, next⟩

/-- With an in-range input and at least one nonempty script, one
typed allocation leads to the flag tests on the initialized engine. -/
theorem prepareChecks {i count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (nonempty : word len ≠ 0 ∨ r 11 ≠ 0)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : ObjectRuntime p live respond ⟨btcdRV64NewEngineBase, r, m⟩ sp (r 27)
      (btcdRV64NewEngineBase + 226) btcdRV64EngineTypeBase btcdRV64EngineType 440) :
    ∃ vm t, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
      btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t ∧
      BeforeChecks p live sp vm m r e.script (word len) e.cap t := by
  obtain ⟨s, path, req⟩ := requestEngine env.engine.1 env.engine.2.1 env.engine.2.2.2
    env.jump.1 env.jump.2.1 env.jump.2.2.2 env.write env.aligned e nonempty stack guard room
  have call := req.call env.allocator.1 env.allocator.2.1 env.allocator.2.2.2
    env.engineType.1 env.engineType.2.1 env.engineType.2.2.2
  obtain ⟨⟨pc, rs, out⟩, answer, resumeCall, fresh⟩ := runtime s path call
  obtain ⟨_, link, rsp, tg, _, frame, saved⟩ := req
  have dest : pc = btcdRV64NewEngineBase + 226 := resumeCall.1.trans link
  subst pc
  obtain ⟨back, top, thread, keep⟩ := resumeCall
  have prior : Preserved live sp 296 m out := (Core.Heap.of_framed frame).respond keep
  obtain ⟨t, run, result⟩ :=
    afterAllocation (rs := rs) env prior fresh (saved.afterCall env.frame keep)
      (top.trans rsp) (thread.trans tg)
  exact ⟨rs 10, t, ⟨s, _, path, call, answer, ⟨back, top, thread, keep⟩, rfl, fresh, run⟩, result⟩

/-- From NewEngine entry with an in-range input, nonempty script pair,
CLEANSTACK and SIGPUSHONLY off, a disabled barrier and a locking script
outside the active P2SH template, one successful allocation reaches
the second newobject call with an initialized engine and all saved
arguments. -/
theorem requestScriptsUnlessHash {i count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (nonempty : word len ≠ 0 ∨ r 11 ≠ 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (outside : OutsideHash p live m sp r)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : ObjectRuntime p live respond ⟨btcdRV64NewEngineBase, r, m⟩ sp (r 27)
      (btcdRV64NewEngineBase + 226) btcdRV64EngineTypeBase btcdRV64EngineType 440) :
    ∃ vm t, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
      btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t ∧
      AtPair p live sp vm m r e.script (word len) e.cap t := by
  obtain ⟨vm, ⟨pc, current, heap⟩, path, addr, ptr, flags, rsp, tg, fresh, ⟨before, init⟩,
    args, next⟩ := prepareChecks env e nonempty stack guard room runtime
  dsimp only at addr ptr flags rsp tg init args next
  subst pc heap
  have setup := env.after next
  have readable : DataAccess p.readable vm 4 := by
    simpa using Spend.rvSlot (off := 0) (n := 4) fresh.1.2.1 fresh.2.2.1
      (by decide) (by decide) (by decide)
  have pair : CheckedArrives p
      ⟨btcdRV64NewEngineBase + 374, current, fields (storeLE 440 before vm 0) vm r⟩
      (PairRequest (fields (storeLE 440 before vm 0) vm r) sp vm (current 27)) := by
    by_cases len23 : r 11 = 23
    · exact requestPairUnlessHash setup.engine.1 setup.engine.2.1 setup.engine.2.2.2
        setup.jump.1 setup.jump.2.1 setup.jump.2.2.2 setup.read setup.write setup.aligned
        readable (by rw [flags]; exact clean) (by rw [flags]; exact push)
        (outside.saved next fresh.2.2.2 args (fields_flags ..)) rsp ptr
    exact requestPair setup.engine.1 setup.engine.2.1 setup.engine.2.2.2
      setup.jump.1 setup.jump.2.1 setup.jump.2.2.2 setup.read setup.write setup.aligned
      readable (by rw [flags]; exact clean) (by rw [flags]; exact push)
      (fun eq => len23 (args.pkLength.symm.trans eq)) rsp ptr
  obtain ⟨t, tail, req⟩ := pair
  rw [tg] at req
  exact ⟨vm, t, path.append tail, atPair env fresh next rfl args req⟩

/-- From NewEngine entry with an in-range input, nonempty script pair,
CLEANSTACK and SIGPUSHONLY off, a disabled barrier and locking script
length other than 23, one successful allocation reaches the second
newobject call with an initialized engine and all saved arguments. -/
theorem requestScripts {i count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (nonempty : word len ≠ 0 ∨ r 11 ≠ 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0) (short : r 11 ≠ 23)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : ObjectRuntime p live respond ⟨btcdRV64NewEngineBase, r, m⟩ sp (r 27)
      (btcdRV64NewEngineBase + 226) btcdRV64EngineTypeBase btcdRV64EngineType 440) :
    ∃ vm t, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
      btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t ∧
      AtPair p live sp vm m r e.script (word len) e.cap t := by
  exact requestScriptsUnlessHash env e nonempty clean push (fun _ eq => (short eq).elim)
    stack guard room runtime

end BtcLean.Impl.ISA.RV64.NewEngine
