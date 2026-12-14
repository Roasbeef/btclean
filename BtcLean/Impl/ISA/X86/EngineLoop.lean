import BtcLean.Impl.ISA.X86.EngineLive

/-!
  # Reaching the x86-64 constructor's script loop

  The first object must remain live when the second is allocated.
  Both allocator responses may return arbitrary initial contents.
  All six fields of the second object come from the caller's spills.

  Checked claims:
  * The second allocation reaches the parser loop with both headers.
  * Any engine model retained by the response and header stores
    holds at the first loop test.
  * Two explicit allocations suffice from entry to this loop.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt withObject kept_before)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State}
  {f : Flags} {s : State} {m : Memory} {sp fs vm pair script len cap : Word} {r : Nat → Word}

/-- The machine and heap at the first loop test, before the first
call to checkScriptParses. -/
structure AtLoop (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop where
  /-- The loop starts at the linked index comparison. -/
  pc : t.pc = btcdAMD64NewEngineBase + 1159
  /-- The constructor stack is restored after the second allocation. -/
  top : t.regs 4 = sp + 8
  /-- The frame pointer points to the saved caller BP. -/
  base : t.regs 5 = sp + 192
  /-- The caller's goroutine is still running. -/
  thread : t.regs 14 = r 14
  /-- The thread segment base is unchanged. -/
  segment : t.fsBase = fs
  /-- The low half of XMM15 remains zero. -/
  low : t.regs 46 = 0
  /-- The high half of XMM15 remains zero. -/
  high : t.regs 47 = 0
  /-- The cursor points to the first of the two slice headers. -/
  cursor : t.regs 0 = pair
  /-- The first iteration has index zero. -/
  index : t.regs 3 = 0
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

/-- The engine, two written headers and constructor frame carry
the indicated engine model from loop entry through loop exit. -/
def PairData (model : Memory → Prop) (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (heap : Memory) : Prop :=
  Allocated p live sp vm 440 ∧ Allocated p (withObject live vm 440) sp pair 48 ∧ model heap ∧
  SliceAt heap pair script len cap ∧ SliceAt heap (pair + 24) (r 0) (r 3) (r 1) ∧
  readLE heap (sp + 176) 8 = pair ∧ readLE heap (sp + 184) 8 = vm ∧
  Spills m heap sp r script len cap ∧ Preserved live sp 296 m heap

/-- The machine starts the loop at index zero with both headers and
the engine model specified by the caller. -/
def AtLoopWith (model : Memory → Prop) (p : Permissions) (live : Word → Prop)
    (sp fs vm pair : Word) (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) :
    Prop :=
  t.pc = btcdAMD64NewEngineBase + 1159 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 192 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = pair ∧ t.regs 3 = 0 ∧ PairData model p live sp vm pair m r script len cap t.mem

/-- A successful response to the pair request reaches loop entry
with both slice headers and any engine property preserved by the
allocation and header writes. -/
theorem ObjectCall.toLoopWith {model : Memory → Prop} (env : Setup p live sp m)
    (call : ObjectCall p sp (r 14) fs (btcdAMD64NewEngineBase + 824) btcdAMD64ScriptPairTypeBase
      btcdAMD64ScriptPairType 48 s)
    (engine : Allocated p live sp vm 440) (slot : readLE s.mem (sp + 184) 8 = vm)
    (saved : Spills m s.mem sp r script len cap) (prior : Preserved live sp 296 m s.mem)
    (retain : ∀ {pair heap}, Allocated p (withObject live vm 440) sp pair 48 →
      Keeps (withObject live vm 440) s.mem heap →
      model (writeHeaders heap sp pair script len cap r))
    (runtime : ObjectRuntime p (withObject live vm 440) respond s sp (r 14) fs
      (btcdAMD64NewEngineBase + 824) btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType 48) :
    ∃ pair t, ViaObject p (withObject live vm 440) respond sp (r 14) fs
      (btcdAMD64NewEngineBase + 824) btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType 48
        pair s t ∧ AtLoopWith model p live sp fs vm pair m r script len cap t := by
  obtain ⟨⟨pc, rs, flags, out, tls⟩, answer, resumeCall, array⟩ := runtime s .refl call
  have ⟨_, rsp, bp, tg, segment, low, high, _, link, _⟩ := call
  have dest : pc = btcdAMD64NewEngineBase + 824 :=
    resumeCall.1.trans (by rw [rsp]; exact link)
  have base : tls = fs := resumeCall.2.2.2.2.1.trans segment
  subst pc tls
  have ⟨_, top, base, thread, _, low', high', retained⟩ := resumeCall
  have pos : rs 4 = sp + 8 := top.trans (by rw [rsp])
  have keep := kept_before retained
  have prev : Preserved live sp 296 m out := prior.respond keep
  have ready := env.after prev
  have image := ready.engine
  have args := saved.afterCall env.frame keep
  have localPtr : readLE out (sp + 184) 8 = vm := by
    have liveSlot : Span live (sp + 184) 8 := by
      simpa [BitVec.add_assoc] using env.frame.field 112 8 (by decide)
    exact (keep.read liveSlot).trans slot
  have text := array.apart (image.2.2.1.mono (fun _ h => .inl h))
  have flag := array.apart (ready.protectedFlag.mono (fun _ h => .inl h))
  obtain ⟨_, t, trace, addr, stack, frame, g, lo, hi, seg, cursor, idx, mem⟩ :=
    installHeaders (r := rs) (f := flags) (fs := fs)
      image.1 image.2.1 text image.2.2.2 env.write array.2.2.2
      flag env.flag ready.disabled env.read array.2.1 args pos rfl
  obtain ⟨first, second, localArray⟩ := writtenHeaders out r script len cap array.2.2.2
  refine ⟨rs 0, t, ⟨s, _, .refl, call, answer, resumeCall, rfl, array, trace⟩, addr, stack,
    frame.trans (base.trans bp), g.trans (thread.trans tg), seg,
    lo.trans (low'.trans low), hi.trans (high'.trans high), cursor, idx, engine, array,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [mem]
  · exact retain array retained
  · exact first
  · exact second
  · exact localArray
  · exact engine_slot localPtr array.2.2.2 script len cap r
  · exact args.afterHeaders array.2.2.2
  · exact preserved_headers prev array script len cap r

/-- A response to the actual second request supplies a fresh array.
The linked stores yield both slice headers, and the initialized engine
is preserved through the loop entry. -/
theorem AtPair.toLoop (env : Setup p live sp m)
    (atCall : AtPair p live sp fs vm m r script len cap s)
    (runtime : ObjectRuntime p (withObject live vm 440) respond s sp (r 14) fs
      (btcdAMD64NewEngineBase + 824) btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType 48) :
    ∃ pair t, ViaObject p (withObject live vm 440) respond sp (r 14) fs
      (btcdAMD64NewEngineBase + 824) btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType 48
        pair s t ∧ AtLoop p live sp fs vm pair m r script len cap t := by
  obtain ⟨call, engine, init, slot, saved, prior⟩ := atCall
  obtain ⟨pair, t, path, addr, top, base, g, seg, low, high, ptr, idx, fresh, alloc, initialized,
    unlock, lock, pairSlot, vmSlot, args, kept⟩ :=
    call.toLoopWith (model := fun heap => Initialized heap vm r) env engine slot saved prior
      (fun array keep => (init.afterCall engine keep).afterHeaders engine array script len cap)
      runtime
  exact ⟨pair, t, path, addr, top, base, g, seg, low, high, ptr, idx, fresh, alloc, initialized,
    unlock, lock, pairSlot, vmSlot, args, kept⟩

/-- A finite path from entry through both typed allocations, with
the engine added to the live set for the second one. -/
def ViaPair (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs vm pair : Word) (r : Nat → Word) (f : Flags) (m : Memory) (t : State) : Prop :=
  ∃ s, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
    btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ s ∧
    ViaObject p (withObject live vm 440) respond sp (r 14) fs (btcdAMD64NewEngineBase + 824)
      btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType 48 pair s t

/-- The two successful allocation contracts apply in order. The second
applies from a state reached after the first allocation. -/
def Objects (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) : Prop :=
  ObjectRuntime p live respond ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ sp (r 14) fs
    (btcdAMD64NewEngineBase + 261) btcdAMD64EngineTypeBase btcdAMD64EngineType 440 ∧
  ∀ vm s, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
    btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ s →
    ObjectRuntime p (withObject live vm 440) respond s sp (r 14) fs
      (btcdAMD64NewEngineBase + 824) btcdAMD64ScriptPairTypeBase btcdAMD64ScriptPairType 48

/-- For a nonempty pair with locking script length other than 23,
CLEANSTACK and SIGPUSHONLY off, the disabled write barrier and sufficient
stack, the constructor reaches its parser loop after two allocations.
Both slice headers and the initialized engine are available there. -/
theorem enterLoop {i count len : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len)
    (nonempty : word len ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false) (short : r 3 ≠ 23)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (runtime : Objects p live respond sp fs r f m) :
    ∃ vm pair t, ViaPair p live respond sp fs vm pair r f m t ∧
      AtLoop p live sp fs vm pair m r e.script (word len) e.cap t := by
  obtain ⟨vm, s, path, start⟩ :=
    requestScripts env e nonempty clean push short stack lo hi guard room runtime.1
  obtain ⟨pair, t, rest, result⟩ := start.toLoop env (runtime.2 vm s path)
  exact ⟨vm, pair, t, ⟨s, path, rest⟩, result⟩

end BtcLean.Impl.ISA.X86.NewEngine
