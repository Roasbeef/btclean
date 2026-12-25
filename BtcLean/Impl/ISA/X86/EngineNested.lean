import BtcLean.Impl.ISA.X86.BuildWitnessNestedReturn
import BtcLean.Impl.ISA.X86.EngineRedeem

/-!
  # btcd's NewEngine for a witness program inside P2SH on x86-64

  The witness flag and the P2SH flag are on. The input script is one direct push of
  the redeem script, and the redeem script is a witness program. It has at least 7
  bytes, as every P2WPKH and P2WSH program has.

  Checked claims:
  * NewEngine builds the push of the redeem script and finds it equal to the input
    script.
  * It returns the engine that holds the version and the program, and a nil error.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded roots stackStores withObject)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.BuildWitness (Fixed NestedCode helperLive lowest pushFrame)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m heap : Memory}
  {r : Nat → Word} {sp fs vm pair base : Word} {f : Flags} {access : Prop}
  {code : Array (BitVec 8)} {sig pk program : List UInt8} {ver i count n : Nat}

/-- The linked code and data that only the search for a nested program uses. -/
structure PushCode (p : Permissions) (live : Word → Prop) (m : Memory) (sp : Word) : Prop where
  /-- The function that builds the push of the redeem script. -/
  body : Loaded live sp m btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush
    (UserSpan p.executable btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size)
  /-- The type of an array of one byte. -/
  single : Loaded live sp m btcdAMD64TrueTypeBase btcdAMD64TrueType
    (UserSpan p.readable btcdAMD64TrueTypeBase btcdAMD64TrueType.size)
  /-- The function that makes a longer array. -/
  grow : Loaded live sp m btcdAMD64GrowSliceBase btcdAMD64GrowSlice
    (UserSpan p.executable btcdAMD64GrowSliceBase btcdAMD64GrowSlice.size)
  /-- The type of a byte. -/
  byte : Loaded live sp m btcdAMD64ByteTypeBase btcdAMD64ByteType
    (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size)
  /-- The function that copies bytes. -/
  move : Loaded live sp m btcdAMD64MemmoveBase btcdAMD64Memmove
    (UserSpan p.executable btcdAMD64MemmoveBase btcdAMD64Memmove.size)
  /-- The entry of the comparison. -/
  equal : Loaded live sp m btcdAMD64MemEqualBase btcdAMD64MemEqual
    (UserSpan p.executable btcdAMD64MemEqualBase btcdAMD64MemEqual.size)
  /-- The comparison. -/
  compare : Loaded live sp m btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody
    (UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)

/-- A loaded symbol is in place for the witness helper. -/
private theorem fixed (deep : RedeemStack p live respond m r f sp fs)
    (h : Loaded live sp heap base code access) :
    Fixed (roots live vm pair) sp heap base code access :=
  ⟨h.1, h.2.1, h.2.2.1.mono fun _ mine => .inl (.inl mine),
    lowest_join (deep.free _ _ h.2.2.1 h.2.2.2) h.2.2.2⟩

/-- All code for a nested program is in place for the witness helper. -/
theorem PushCode.nested (h : PushCode p live m sp) (env : Setup p live sp m)
    (code : WitnessCode p live m sp) (deep : RedeemStack p live respond m r f sp fs)
    (kept : Preserved live sp 296 m heap) : NestedCode p (roots live vm pair) sp heap where
  body := fixed deep (h.body.after kept)
  object := fixed deep (env.allocator.after kept)
  single := fixed deep (h.single.after kept)
  grow := fixed deep (h.grow.after kept)
  byte := fixed deep (h.byte.after kept)
  move := fixed deep (h.move.after kept)
  equal := fixed deep (h.equal.after kept)
  compare := fixed deep (h.compare.after kept)
  split := fixed deep (code.split.after kept)
  build := fixed deep (code.build.after kept)

/-- After the four allocations, the runtime answers the three requests for the push of
`n` bytes at `src`. It keeps the live bytes and both objects. -/
def PushRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (src : Word) (n : Nat) : Prop :=
  ∀ vm pair main alt s, ViaStacks p live respond sp fs vm pair main alt r f m s →
    CanonicalPush.Runtime p (helperLive (roots live vm pair) sp) respond (pushFrame sp) (r 14) fs
      src n s

/-- The words of a program inside the input script at `script`. -/
def nestedWords (script cap : Word) (ver size : Nat) : ProgramWords :=
  ⟨word ver, script + 3, word size, cap⟩

private theorem allocated {g link ptr a b : Word} {n : Nat} {live : Word → Prop} {s t : State}
    (h : ViaStack p live respond a g b link n ptr s t) : Allocated p live a ptr (24 * n) := by
  obtain ⟨_, _, _, _, _, _, _, obj, _⟩ := h
  exact obj

/-- What NewEngine does between its four allocations and its test of the program pointer, for
a program inside P2SH. The runtime answers the three requests of canonicalDataPushScript. -/
def Pushed (p : Permissions) (respond : State → Option State) (s t : State) : Prop :=
  ∃ b g fs src n, n ≤ 75 ∧ CanonicalPush.Via p respond b g fs src n s t

/-- For a P2SH input whose input script is the direct push of a witness program, the
constructor reaches its test of the program pointer. The engine is complete, with the P2SH
mark and with this program. Two registers hold the arguments of the output lookup. -/
theorem nested_ready (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (observed : e.WitnessFields live n)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (on : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = true)
    (active : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (runtime : Objects p live respond sp fs r f m)
    (engine : ∀ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t →
      ClearAt true sp vm 440)
    (array : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t → ClearAt true sp pair 48)
    (free : StackClearAt true live sp) (deep : RedeemStack p live respond m r f sp fs)
    (image : ParserImage p live m sp (r 14)) (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 14) e.script e.cap sig)
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (lock : Script.isPayToScriptHash pk = true)
    (bound : sig.length ≤ 10000) (valid : Script.isPushOnly sig = true)
    (plain : Script.witnessProgram? pk = none)
    (found : Script.witnessProgram? (FinalData.last sig).data = some (ver, program))
    (single : sig = UInt8.ofNat (FinalData.last sig).data.length :: (FinalData.last sig).data)
    (wide : 8 ≤ sig.length ∨ Execute.Blocks p) (support : StackSetup p live sp m)
    (allocations : StackAllocations p live respond sp fs r f m) (code : WitnessCode p live m sp)
    (more : PushCode p live m sp)
    (answers : PushRuntime p live respond sp fs r f m (e.script + 1)
      (FinalData.last sig).data.length) (src : Transaction p live sp (r 7)) :
    ∃ vm pair main alt s t c, (program.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
      (Clear sp vm 440 ∧ Clear sp pair 48 ∧ e.script + 3 ≠ 0) ∧
      ViaStacks p live respond sp fs vm pair main alt r f m s ∧ Pushed p respond s t ∧
      ReadyToLook (helped (some (nestedWords e.script c ver program.length))
        (closed true m vm pair e.script (word sig.length) e.cap r main alt) vm)
        p live sp fs vm pair m r e.script (word sig.length) e.cap main alt t := by
  obtain ⟨vm, pair, u, pairPath, parsed, _⟩ := parseScriptsHash env e clean push active
    stack lo hi runtime engine array free image scanner first second size lock bound valid
  obtain ⟨u, main, alt, s, objects, path, one, two, call, data⟩ :=
    parsed.markedBuild e pairPath observed env support allocations minimal on active
  have ⟨w, viaObject, _⟩ := objects
  have clearAt := engine vm w viaObject
  have area := deep.scratch objects clearAt.clear (array vm pair u objects).clear
  have length : pk.length = 23 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at lock
    exact lock.1.1.1
  have span := (second.access.lookup 0 (by omega)).2.2.1
  have few := Program.size found
  have total : sig.length = (FinalData.last sig).data.length + 1 := by
    have := congrArg List.length single
    simpa using this
  have searched : ∃ t c, (program.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
      CanonicalPush.Via p respond (pushFrame sp) (r 14) fs (e.script + 1)
        (FinalData.last sig).data.length s t ∧
      Searched live (some (nestedWords e.script c ver program.length)) (lowest sp) 457 sp vm pair
        s t := by
    obtain ⟨pc, top, bp, thread, seg, low₀, high₀, dest, self, ptr, len, most, text, length, _,
      -⟩ := id call
    have build := code.build.after data.kept
    have test := code.test.after data.kept
    have marked : readLE s.mem (vm + 82) 1 = 1 :=
      (data.bytes.read 82 1 (by decide)).trans (by simp [opened, mark, readByte, storeLE])
    obtain ⟨t, via, pc', rsp, rbp, g, fs', l, h, nil, -, c, mid, fits, keep, mem⟩ :=
      BuildWitness.returns_nested (R := roots live vm pair) (respond := respond) pc top dest
        (by decide) self ptr len most text (length.trans size) low₀ high₀ (by omega) plain valid
        found single wide ⟨build.1, build.2.1, test.1, test.2.1⟩
        (by rw [thread]; exact deep.access env first image scanner code data.kept bound)
        (more.nested env code deep data.kept)
        (witnessAccess second.access.layout.read env.read)
        (witnessAccess second.access.layout.write env.write) (area.engine.field 82 1 (by decide))
        (data.engine.1.2.1.field 82 1 (by decide)) marked span
        (free _ _ second.backing second.outside.1).clear.witness
        (fun i hi => (data.kept.byte second.backing second.outside.1 hi).trans
          (second.contents i hi))
        (first.backing.mono fun _ mine => .inl (.inl mine))
        (env.protectedFlag.mono fun _ mine => .inl (.inl mine)) data.engine.2.1
        clearAt.clear.witness.flip (data.engine.apart build.2.2.1)
        (data.engine.apart env.protectedFlag)
        (by rw [thread, seg]; exact answers vm pair main alt s path)
    rw [thread, seg] at via
    exact ⟨t, c, fits, via, pc', rsp, rbp, g, fs', l.trans low₀.symm, h.trans high₀.symm, nil, mid,
      keep, mem⟩
  obtain ⟨t, c, fits, via, back⟩ := searched
  obtain ⟨_, t', tail, ready⟩ := call.resumed (hash := true) data back one two env src area
  have nonnull : e.script + 3 ≠ 0 := by
    intro bad
    have low := ((first.access.lookup 0 (by omega)).2.2.1.2 0 (by omega)).1
    rw [show e.script + BitVec.ofNat 64 0 = e.script from BitVec.add_zero _] at low
    have := congrArg BitVec.toNat bad
    rw [BitVec.toNat_add] at this
    change (e.script.toNat + 3) % 2 ^ 64 = 0 at this
    omega
  exact ⟨vm, pair, main, alt, s, _, c, fits, ⟨clearAt.clear, (array vm pair u objects).clear,
    nonnull⟩, path, ⟨_, _, _, _, _, by omega, via.append tail⟩, ready⟩

/-- For a P2SH input whose input script is the direct push of a witness program, the
constructor returns the engine with the P2SH mark and with this program, and a nil
error. -/
theorem returns_nested (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (observed : e.WitnessFields live n)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (on : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = true)
    (active : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (runtime : Objects p live respond sp fs r f m)
    (engine : ∀ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t →
      ClearAt true sp vm 440)
    (array : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t → ClearAt true sp pair 48)
    (free : StackClearAt true live sp) (deep : RedeemStack p live respond m r f sp fs)
    (image : ParserImage p live m sp (r 14)) (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 14) e.script e.cap sig)
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (lock : Script.isPayToScriptHash pk = true)
    (bound : sig.length ≤ 10000) (valid : Script.isPushOnly sig = true)
    (plain : Script.witnessProgram? pk = none)
    (found : Script.witnessProgram? (FinalData.last sig).data = some (ver, program))
    (single : sig = UInt8.ofNat (FinalData.last sig).data.length :: (FinalData.last sig).data)
    (wide : 8 ≤ sig.length ∨ Execute.Blocks p) (support : StackSetup p live sp m)
    (allocations : StackAllocations p live respond sp fs r f m) (code : WitnessCode p live m sp)
    (more : PushCode p live m sp) (arguments : FetchArguments m r sp)
    (answers : PushRuntime p live respond sp fs r f m (e.script + 1)
      (FinalData.last sig).data.length) (src : Transaction p live sp (r 7)) :
    ∃ vm pair main alt t c, (program.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
      Built true p live respond sp fs vm pair main alt r f m e.script (word sig.length) e.cap t
        (some (nestedWords e.script c ver program.length)) := by
  obtain ⟨vm, pair, main, alt, s, t, c, fits, ⟨engine', array', nonnull⟩, path, pushed, ready⟩ :=
    nested_ready env e observed clean push minimal on active stack lo hi runtime engine array free
      deep image scanner first second size lock bound valid plain found single wide support
      allocations code more answers src
  obtain ⟨before, out, final, ret, last, ok⟩ :=
    ReadyWith.finishBuilt (hash := true) ready.1 env stack canonical free engine' array' image
      second code (by
        rintro w ⟨⟩
        exact ⟨nonnull, arguments⟩)
  obtain ⟨_, _, _, _, _, few, via⟩ := pushed
  exact ⟨vm, pair, main, alt, out, c, fits, s, before, path,
    .inr ⟨_, _, _, _, _, few, via.append final⟩, ret, last, ok⟩

end BtcLean.Impl.ISA.X86.NewEngine
