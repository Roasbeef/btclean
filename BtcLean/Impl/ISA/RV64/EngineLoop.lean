import BtcLean.Impl.ISA.RV64.EngineLive

/-!
  # Reaching the RV64 constructor's script loop

  The first object must remain live when the second is allocated.
  Both allocator responses may return arbitrary initial contents.
  All six fields of the second object come from the caller's spills.

  Checked claims:
  * The loop retains any engine property preserved by the allocation and headers.
  * The second allocation reaches the parser loop with both headers.
  * Two explicit allocations suffice from entry to this loop.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State}
  {s : State} {m : Memory} {sp vm pair script len cap : Word} {r : Nat → Word}

/-- The machine and heap at the first loop test, before the first
call to checkScriptParses. -/
structure AtLoop (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop where
  /-- The loop starts at the linked index comparison. -/
  pc : t.pc = btcdRV64NewEngineBase + 894
  /-- The constructor stack is restored after the second allocation. -/
  top : t.regs 2 = sp
  /-- The caller's goroutine is still running. -/
  thread : t.regs 27 = r 27
  /-- The cursor points to the first of the two slice headers. -/
  cursor : t.regs 10 = pair
  /-- The first iteration has index zero. -/
  index : t.regs 11 = 0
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

/-- The engine, two written headers and constructor frame carry
the indicated engine model from loop entry through loop exit. -/
def PairData (model : Memory → Prop) (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (heap : Memory) : Prop :=
  Allocated p live sp vm 440 ∧ Allocated p (withObject live vm 440) sp pair 48 ∧ model heap ∧
  SliceAt heap pair script len cap ∧ SliceAt heap (pair + 24) (r 10) (r 11) (r 12) ∧
  readLE heap (sp + 184) 8 = pair ∧ readLE heap (sp + 192) 8 = vm ∧
  Spills heap sp r script len cap ∧ Preserved live sp 296 m heap

/-- The machine starts the loop at index zero with both headers and
the engine model specified by the caller. -/
def AtLoopWith (model : Memory → Prop) (p : Permissions) (live : Word → Prop)
    (sp vm pair : Word) (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) :
    Prop :=
  t.pc = btcdRV64NewEngineBase + 894 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
  t.regs 10 = pair ∧ t.regs 11 = 0 ∧ PairData model p live sp vm pair m r script len cap t.mem

/-- A successful response to the pair request reaches loop entry
with both slice headers and any engine property preserved by the
allocation and header writes. -/
theorem ObjectCall.toLoopWith {model : Memory → Prop} (env : Setup p live sp m)
    (call : ObjectCall p sp (r 27) (btcdRV64NewEngineBase + 682) btcdRV64ScriptPairTypeBase
      btcdRV64ScriptPairType 48 s)
    (engine : Allocated p live sp vm 440) (slot : readLE s.mem (sp + 192) 8 = vm)
    (saved : Spills s.mem sp r script len cap) (prior : Preserved live sp 296 m s.mem)
    (retain : ∀ {pair heap}, Allocated p (withObject live vm 440) sp pair 48 →
      Keeps (withObject live vm 440) s.mem heap →
      model (writeHeaders heap sp pair script len cap r))
    (runtime : ObjectRuntime p (withObject live vm 440) respond s sp (r 27)
      (btcdRV64NewEngineBase + 682) btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType 48) :
    ∃ pair t, ViaObject p (withObject live vm 440) respond sp (r 27)
      (btcdRV64NewEngineBase + 682) btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType 48
        pair s t ∧ AtLoopWith model p live sp vm pair m r script len cap t := by
  obtain ⟨⟨pc, rs, out⟩, answer, back, array⟩ := runtime s .refl call
  have dest : pc = btcdRV64NewEngineBase + 682 := back.1.trans call.2.1
  subst pc
  have pos : rs 2 = sp := back.2.1.trans call.2.2.1
  have g : rs 27 = r 27 := back.2.2.1.trans call.2.2.2.1
  have keep := kept_before back.2.2.2
  have prev : Preserved live sp 296 m out := prior.respond keep
  have ready := env.after prev
  have image := ready.engine
  have args := saved.afterCall env.frame keep
  have localPtr : readLE out (sp + 192) 8 = vm := by
    have liveSlot : Span live (sp + 192) 8 := by
      simpa [BitVec.add_assoc] using env.frame.2.field 120 8 (by decide)
    exact (keep.read liveSlot).trans slot
  have text := array.apart (image.2.2.1.mono (fun _ h => .inl h))
  have flag := array.apart (ready.protectedFlag.mono (fun _ h => .inl h))
  obtain ⟨t, trace, addr, top, thread, cursor, idx, mem⟩ :=
    installHeaders (r := rs) image.1 image.2.1 text image.2.2.2 env.write array.2.2.2
      flag env.flag ready.disabled env.read env.aligned array.2.1 array.2.2.1 args pos rfl
  obtain ⟨first, second, localArray⟩ := writtenHeaders out r script len cap array.2.2.2
  refine ⟨rs 10, t, ⟨s, _, .refl, call, answer, back, rfl, array, trace⟩, addr, top,
    thread.trans g, cursor, idx, engine, array, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [mem]
  · exact retain array back.2.2.2
  · exact first
  · exact second
  · exact localArray
  · exact engine_slot localPtr array.2.2.2 script len cap r
  · exact args.afterHeaders array.2.2.2
  · exact preserved_headers prev array script len cap r

/-- A response to the actual second request supplies a fresh array.
The linked stores yield both slice headers, and the initialized engine
is preserved through the loop entry. -/
theorem AtPair.toLoop (env : Setup p live sp m) (atCall : AtPair p live sp vm m r script len cap s)
    (runtime : ObjectRuntime p (withObject live vm 440) respond s sp (r 27)
      (btcdRV64NewEngineBase + 682) btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType 48) :
    ∃ pair t, ViaObject p (withObject live vm 440) respond sp (r 27)
      (btcdRV64NewEngineBase + 682) btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType 48
        pair s t ∧ AtLoop p live sp vm pair m r script len cap t := by
  obtain ⟨call, engine, init, slot, saved, prior⟩ := atCall
  obtain ⟨pair, t, path, addr, top, g, ptr, idx, fresh, alloc, initialized, unlock, lock,
    pairSlot, vmSlot, args, kept⟩ :=
    call.toLoopWith (model := fun heap => Initialized heap vm r) env engine slot saved prior
      (fun array keep => (init.afterCall engine keep).afterHeaders engine array script len cap)
      runtime
  exact ⟨pair, t, path, addr, top, g, ptr, idx, fresh, alloc, initialized, unlock, lock,
    pairSlot, vmSlot, args, kept⟩

/-- A finite path from entry through both typed allocations, with
the engine added to the live set for the second one. -/
def ViaPair (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp vm pair : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  ∃ s, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
    btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ s ∧
    ViaObject p (withObject live vm 440) respond sp (r 27) (btcdRV64NewEngineBase + 682)
      btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType 48 pair s t

/-- The two successful allocation contracts apply in order. The second
applies from a state reached after the first allocation. -/
def Objects (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp : Word) (r : Nat → Word) (m : Memory) : Prop :=
  ObjectRuntime p live respond ⟨btcdRV64NewEngineBase, r, m⟩ sp (r 27)
    (btcdRV64NewEngineBase + 226) btcdRV64EngineTypeBase btcdRV64EngineType 440 ∧
  ∀ vm s, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
    btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ s →
    ObjectRuntime p (withObject live vm 440) respond s sp (r 27)
      (btcdRV64NewEngineBase + 682) btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType 48

/-- For a nonempty pair with locking script length other than 23,
CLEANSTACK and SIGPUSHONLY off, the disabled write barrier and sufficient
stack, the constructor reaches its parser loop after two allocations.
Both slice headers and the initialized engine are available there. -/
theorem enterLoop {i count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (nonempty : word len ≠ 0 ∨ r 11 ≠ 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0) (short : r 11 ≠ 23)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : Objects p live respond sp r m) :
    ∃ vm pair t, ViaPair p live respond sp vm pair r m t ∧
      AtLoop p live sp vm pair m r e.script (word len) e.cap t := by
  obtain ⟨vm, s, path, start⟩ := requestScripts env e nonempty clean push short stack guard room
    runtime.1
  obtain ⟨pair, t, rest, result⟩ := start.toLoop env (runtime.2 vm s path)
  exact ⟨vm, pair, t, ⟨s, path, rest⟩, result⟩

end BtcLean.Impl.ISA.RV64.NewEngine
