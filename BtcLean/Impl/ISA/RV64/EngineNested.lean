import BtcLean.Impl.ISA.RV64.BuildWitnessNestedReturn
import BtcLean.Impl.ISA.RV64.EngineNestedFields
import BtcLean.Impl.ISA.RV64.EngineRedeem

/-!
# btcd's NewEngine for a witness program inside P2SH on RV64

The witness flag and the P2SH flag are on. The input script is one direct push of the
redeem script, and the redeem script is a witness program.

Checked claim:

* `returns_nested`: the constructor builds the push of the redeem script and finds it equal
  to the input script. It returns the engine that holds the version and the program, and
  a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.FinalToken (last)
open BtcLean.Impl.ISA.RV64.BuildWitness (Fixed NestedCode frame helperLive pushFrame)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m heap : Memory}
  {r : Nat → Word} {sp vm pair base : Word} {access : Prop} {code : Array (BitVec 8)}
  {sig pk program : List UInt8} {ver i count n : Nat}

/-- An executable symbol. -/
abbrev LoadedText (p : Permissions) (live : Word → Prop) (sp : Word) (m : Memory) (base : Word)
    (code : Array (BitVec 8)) : Prop :=
  Loaded live sp m base code (TextAccess p base code.size)

/-- The linked code and data that only the search for a nested program uses. -/
structure PushCode (p : Permissions) (live : Word → Prop) (m : Memory) (sp : Word) : Prop where
  /-- The function that builds the push of the redeem script. -/
  body : LoadedText p live sp m btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush
  /-- The type of an array of one byte. -/
  single : Loaded live sp m btcdRV64TrueTypeBase btcdRV64TrueType
    (Span p.readable btcdRV64TrueTypeBase btcdRV64TrueType.size)
  /-- The trampoline to the function that makes a longer array. -/
  toGrow : LoadedText p live sp m btcdRV64GrowSliceTrampolineBase btcdRV64GrowSliceTrampoline
  /-- The function that makes a longer array. -/
  grow : LoadedText p live sp m btcdRV64GrowSliceBase btcdRV64GrowSlice
  /-- The type of a byte. -/
  byte : Loaded live sp m btcdRV64ByteTypeBase btcdRV64ByteType
    (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size)
  /-- The trampoline to the function that copies bytes. -/
  toMove : LoadedText p live sp m btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline
  /-- The function that copies bytes. -/
  move : LoadedText p live sp m btcdRV64MemmoveBase btcdRV64Memmove
  /-- The trampoline to the comparison. -/
  toEqual : LoadedText p live sp m btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline
  /-- The comparison. -/
  equal : LoadedText p live sp m btcdRV64MemEqualBase btcdRV64MemEqual
  /-- The comparison does not use the vector unit. -/
  scalar : m Execute.vectorFlag = 0 ∧ p.readable Execute.vectorFlag ∧
    Span live Execute.vectorFlag 1 ∧ DisjointRead sp 296 Execute.vectorFlag 1

/-- A loaded symbol is in place for `buildWitnessProgram`. -/
private theorem fixed (deep : RedeemStack p live respond m r sp)
    (h : Loaded live sp heap base code access) :
    Fixed (roots live vm pair) (frame sp) heap base code access :=
  ⟨h.1, h.2.1, h.2.2.1.mono fun _ mine => .inl (.inl mine),
    deepest_join (deep.free _ _ h.2.2.1 h.2.2.2) h.2.2.2⟩

/-- All code for a nested program is in place for `buildWitnessProgram`. -/
theorem PushCode.nested (h : PushCode p live m sp) (env : Setup p live sp m)
    (code : BuildWitness.NativeImage p live m sp) (deep : RedeemStack p live respond m r sp)
    (kept : Preserved live sp 296 m heap) :
    NestedCode p (roots live vm pair) (frame sp) heap where
  body := fixed deep (h.body.after kept)
  toObject := fixed deep (env.jump.after kept)
  object := fixed deep (env.allocator.after kept)
  single := fixed deep (h.single.after kept)
  toGrow := fixed deep (h.toGrow.after kept)
  grow := fixed deep (h.grow.after kept)
  byte := fixed deep (h.byte.after kept)
  toMove := fixed deep (h.toMove.after kept)
  move := fixed deep (h.move.after kept)
  toEqual := fixed deep (h.toEqual.after kept)
  equal := fixed deep (h.equal.after kept)
  scalar := by
    obtain ⟨zero, read, alive, apart⟩ := h.scalar
    refine ⟨?_, read, alive.mono fun _ mine => .inl (.inl mine),
      deepest_join (deep.free _ _ alive apart) apart⟩
    have := kept.byte alive apart (i := 0) (by decide)
    rw [show Execute.vectorFlag + BitVec.ofNat 64 0 = Execute.vectorFlag from
      BitVec.add_zero _] at this
    exact this.trans zero
  split := fixed deep (code.2.after kept)
  build := fixed deep (code.1.1.after kept)

/-- After the four allocations, the runtime answers the three requests for the push of
`n` bytes at `src`. It keeps the live bytes and both objects. -/
def PushRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp : Word) (r : Nat → Word) (m : Memory) (src : Word) (n : Nat) : Prop :=
  ∀ vm pair main alt s, ViaStacks p live respond sp vm pair main alt r m s →
    CanonicalPush.Runtime p (helperLive (roots live vm pair) (frame sp)) respond
      (pushFrame (frame sp)) (r 27) src n s

/-- After the four allocations, the runtime has answered these three requests. -/
def PushAnswers (p : Permissions) (respond : State → Option State) (sp : Word) (r : Nat → Word)
    (src : Word) (n : Nat) (s t : State) : Prop :=
  CanonicalPush.Via p respond (pushFrame (frame sp)) (r 27) src n s t

/-- For a P2SH input whose input script is the direct push of a witness program, the
constructor returns the engine with the P2SH mark and with this program, and a nil
error. -/
theorem returns_nested (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (observed : e.WitnessFields live n)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (on : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (active : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (stack : r 2 = sp + 200)
    (runtime : Objects p live respond sp r m)
    (engine : ∀ vm t, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
      btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t →
      Clear sp vm 440)
    (array : ∀ vm pair t, ViaPair p live respond sp vm pair r m t → Clear sp pair 48)
    (free : StackClear live sp) (deep : RedeemStack p live respond m r sp)
    (image : ParserImage p live m sp (r 27)) (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 27) e.script e.cap sig)
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (lock : Script.isPayToScriptHash pk = true)
    (bound : sig.length ≤ 10000) (valid : Script.isPushOnly sig = true)
    (plain : Script.witnessProgram? pk = none)
    (found : Script.witnessProgram? (last sig).data = some (ver, program))
    (single : sig = UInt8.ofNat (last sig).data.length :: (last sig).data)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (helper : BuildWitness.NativeImage p live m sp)
    (code : Loaded live sp m btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData
      (TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size))
    (more : PushCode p live m sp)
    (fetch : Loaded live sp m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (cache : r 17 ≠ 0) (fetcher : r 9 = 0)
    (answers : PushRuntime p live respond sp r m (e.script + 1) (last sig).data.length)
    (src : Transaction p live sp (r 13)) (even : r 1 &&& ~~~1 = r 1) :
    ∃ vm pair main alt t c, (program.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
      Built true (words (word ver) (e.script + 3) (word program.length) c)
        (PushAnswers p respond sp r (e.script + 1) (last sig).data.length)
        p live respond sp vm pair main alt r m e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, u, pairPath, parsed, _⟩ := parseScriptsHash env e clean push active
    stack runtime engine array free image scanner first second size lock bound valid
  obtain ⟨u, main, alt, s, objects, path, one, two, call, data⟩ :=
    parsed.markedBuild e pairPath observed env support allocations minimal on active
  have ⟨w, viaObject, _⟩ := objects
  have clearAt := engine vm w viaObject
  have pairClear := array vm pair u objects
  have area := deep.scratch objects clearAt pairClear
  have few := Program.size found
  have total : sig.length = (last sig).data.length + 1 := by
    have := congrArg List.length single
    simpa using this
  obtain ⟨pc, link, top, tls, dst, unlock, sigSize, sigCap, ptr, len, _, bit⟩ := call
  obtain ⟨read, write, aligned, guard, room, short, span, outside, contents⟩ :=
    BuildWitness.testResources env image second free data.kept top tls
  have marked : readLE s.mem (vm + 82) 1 = 1 :=
    (data.bytes.read 82 1 (by decide)).trans (by simp [mark, readByte, storeLE])
  have build := helper.1.1.after data.kept
  have test := helper.1.2.after data.kept
  have alive : ∀ {a : Word} {k : Nat}, Span live a k → Span (roots live vm pair) a k :=
    fun h => h.mono fun _ mine => .inl (.inl mine)
  obtain ⟨⟨_, regs, out⟩, via, back, rsp, g, nil, _, c, mid, fits, keep, old, eq⟩ :=
    BuildWitness.returns_nested (R := roots live vm pair) (respond := respond) (s := s)
      (sp := frame sp) (sig := sig) (bytes := pk) pc (top.trans (BuildWitness.caller sp).symm)
      sigSize (len.trans size) (by rw [bit]; split <;> rfl) (by rw [link]; decide +kernel) short
      plain valid found single ⟨⟨build.1, build.2.1⟩, test.1, test.2.1⟩
      (by rw [tls, unlock, sigCap]; exact deep.access env first image scanner code data.kept bound)
      (more.nested env helper deep data.kept)
      (by rw [dst]; exact ⟨Nat.mod_one _, data.engine.1.2.1.field 82 1 (by decide)⟩)
      (by rw [dst]; exact area.engine.field 82 1 (by decide)) (by rw [dst]; exact marked)
      (by rwa [ptr]) (by rwa [ptr]) (by rwa [ptr])
      (by rw [unlock]; exact alive first.backing) (alive env.protectedFlag)
      (by rw [dst]; exact data.engine.2.1) (by rw [dst]; exact data.engine.2.2.1)
      (by
        rw [dst]
        have := area.engine.storeField 352 153 (by decide)
        rw [show deepest sp + BitVec.ofNat 64 352 = frame sp from
          (BuildWitness.lowest_at (frame sp)).1] at this
        exact this.flip)
      (by rw [dst]; exact data.engine.apart build.2.2.1)
      (by rw [dst]; exact data.engine.apart env.protectedFlag)
      (by rw [tls, unlock]; exact answers vm pair main alt s path)
  dsimp only at back rsp g nil old eq
  rw [link] at back
  rw [BuildWitness.caller] at rsp old
  rw [tls, unlock] at via
  rw [dst, unlock] at eq
  subst back
  have held := data.afterKept area env.frame keep old
  have now := held.written (stored_framed mid vm (word ver) (e.script + 3)
    (word program.length) c) (held.bytes.stored _ _ _ _)
  rw [← eq] at now
  have loaded := (env.after now.kept).engine
  obtain ⟨t, run, dest, stack', tg, reg, same⟩ :=
    resumeWitness loaded.1 loaded.2.1 env.read env.aligned rsp nil now.vmSlot
  have start : AtTokenizerWith (nestedStacks vm pair (word sig.length) r main alt (word ver)
      (e.script + 3) (word program.length) c)
      p live sp vm pair m r e.script (word sig.length) e.cap main alt t :=
    ⟨dest, stack', tg.trans (g.trans tls), reg, one, two, by rw [same]; exact now⟩
  have layout := second.access.layout
  have low : sp.toNat = (child sp).toNat + 224 := by
    have := layout.read.1
    conv_lhs => rw [← child_top sp]
    rw [BitVec.toNat_add, show (224 : Word).toNat = 224 from rfl]
    omega
  have nonnull : e.script + 3 ≠ 0 := by
    intro bad
    have span := (first.access.lookup 0 (by omega)).2.2.1.1
    have := congrArg BitVec.toNat bad
    rw [BitVec.toNat_add] at this
    change (e.script.toNat + 3) % 2 ^ 64 = 0 at this
    omega
  obtain ⟨before, t', run', ret, last', ok, fields⟩ :=
    start.finishNested nonnull cache fetcher env free clearAt pairClear fetch
      (lookup_region layout.read env.read) (lookup_region layout.write env.write)
      first.access.guard image.guard image.apart (by have := image.room; omega) src stack even
  exact ⟨vm, pair, main, alt, t', c, fits, s, before, _, path, via.append (run.trans run'), ret,
    last', ok, fields⟩

end BtcLean.Impl.ISA.RV64.NewEngine
