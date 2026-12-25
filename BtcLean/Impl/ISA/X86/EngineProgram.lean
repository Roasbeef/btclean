import BtcLean.Impl.ISA.X86.BuildWitnessNativeReturn
import BtcLean.Impl.ISA.X86.EngineProgramRejoin

/-!
  # x86-64 NewEngine accepts a native witness program

  The locking script is a witness program and the unlocking script is empty.
  P2SH and WITNESS are on. The caller passes a hash cache and a nil fetcher,
  which is all that a version 0 program needs.

  Checked claims:
  * The constructor returns an engine and a nil error, for any number of witness
    elements.
  * The engine holds the version and the program, and starts at the locking
    script.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (of_framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (roots withObject)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp fs : Word} {f : Flags} {pk program : List UInt8} {ver i count n : Nat}

/-- The words of the program in the locking script. -/
def nativeWords (r : Nat → Word) (ver size : Nat) : ProgramWords :=
  ⟨word ver, r 0 + 2, word size, r 1 + -2⟩

/-- On a native witness program the constructor reaches its test of the program
pointer. The engine is complete, and two registers hold the arguments of the
output lookup. -/
theorem program_ready (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count ([] : List UInt8).length)
    (observed : e.WitnessFields live n)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (on : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = true)
    (hash : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (ordinary : Script.isPayToScriptHash pk = false)
    (found : Script.witnessProgram? pk = some (ver, program))
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      ClearAt true sp vm 440 ∧ ClearAt true sp pair 48)
    (free : StackClearAt true live sp)
    (image : ParserImage p live m sp (r 14))
    (first : ParseInput p live m sp (r 14) e.script e.cap [])
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (code : WitnessCode p live m sp) (present : r 0 ≠ 0)
    (src : Transaction p live sp (r 7)) :
    ∃ vm pair main alt t, Clear sp vm 440 ∧ Clear sp pair 48 ∧
      ViaStacks p live respond sp fs vm pair main alt r f m t ∧
      ReadyToLook (helped (some (nativeWords r ver program.length))
        (closed false m vm pair e.script 0 e.cap r main alt) vm)
        p live sp fs vm pair m r e.script 0 e.cap main alt t := by
  have fits := Program.size found
  have low := second.access.layout.read.1
  have eq := congrArg BitVec.toNat (child_top sp)
  rw [BitVec.toNat_add] at eq
  change ((child sp).toNat + 232) % 2 ^ 64 = sp.toNat at eq
  have guard := image.room
  have room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat := by
    have high := env.read.1
    rw [BitVec.toNat_add]
    change _ < (sp.toNat + 136) % 2 ^ 64
    omega
  have full : r 3 ≠ 0 := by
    rw [size]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change pk.length = 0 at this
    omega
  obtain ⟨vm, pair, main, u, v, objects, mainCall, atAlt⟩ :=
    requestAltUnlessHash (sig := []) env e (.inr full) clean push
      (second.outsideHash size (by omega) (.inr ordinary)) stack lo hi first.access.guard room
      runtime apart free (first.step image env) (second.step image env) size (by simp) (by omega)
      support allocations minimal
  obtain ⟨alt, s, altCall, call, data, -⟩ :=
    AtAlt.toBuild env e atAlt observed on hash ((allocations vm pair u objects).2 main v mainCall)
  obtain ⟨engine, array⟩ := apart vm pair u objects
  have path : ViaStacks p live respond sp fs vm pair main alt r f m s :=
    ⟨u, v, objects, mainCall, altCall⟩
  have allocated {g link ptr a b : Word} {n : Nat} {live : Word → Prop} {s t : State}
      (h : ViaStack p live respond a g b link n ptr s t) : Allocated p live a ptr (24 * n) := by
    obtain ⟨_, _, _, _, _, _, _, obj, _⟩ := h
    exact obj
  have span := (second.access.lookup 0 (by omega)).2.2.1
  have back : Returns p s (Searched live (some (nativeWords r ver program.length))
      (BuildWitness.frame sp) 161 sp vm pair s) := by
    obtain ⟨pc, top, bp, thread, seg, low₀, high₀, dest, self, _, none, _, ptr, length, cap,
      _⟩ := call
    have object : UserSpan p.writable vm 440 := data.engine.2.1
    have build := code.build.after data.kept
    obtain ⟨before, t, run, ret, last, pc', rsp, rbp, g, fs', l, h, nil, -, mid, keep, mem⟩ :=
      BuildWitness.returns_native (program := program) (ver := ver) pc top dest (by decide) self
        none ptr (length.trans size) cap present found build.1 build.2.1
        (code.test.after data.kept).1 code.test.2.1 (code.split.after data.kept).1 code.split.2.1
        (witnessAccess second.access.layout.read env.read)
        (witnessAccess second.access.layout.write env.write)
        (by rw [thread]; exact second.access.guard)
        (by rw [thread, data.kept _ _ image.guard image.apart]; omega) span
        (free _ _ second.backing second.outside.1).clear.witness
        (fun i hi => (data.kept.byte second.backing second.outside.1 hi).trans
          (second.contents i hi)) object engine.clear.witness.flip
        (data.engine.apart build.2.2.1) env.flag (env.after data.kept).disabled
        (data.engine.apart env.protectedFlag)
        (free _ _ env.protectedFlag env.separate).clear.witness
    exact ⟨before, t, run, ret, last, pc', rsp, rbp, g, fs', l, h, nil, mid, of_framed keep, mem⟩
  obtain ⟨t, run, ready⟩ := call.readied (hash := false) path data back (allocated mainCall)
    (allocated altCall) env src (.native free engine.clear array.clear)
  exact ⟨vm, pair, main, alt, t, engine.clear, array.clear, run, ready⟩

/-- On a native witness program the constructor returns the engine that holds
the program, and a nil error. -/
theorem returns_program (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count ([] : List UInt8).length)
    (observed : e.WitnessFields live n)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (on : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = true)
    (hash : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (ordinary : Script.isPayToScriptHash pk = false)
    (found : Script.witnessProgram? pk = some (ver, program))
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      ClearAt true sp vm 440 ∧ ClearAt true sp pair 48)
    (free : StackClearAt true live sp)
    (image : ParserImage p live m sp (r 14))
    (first : ParseInput p live m sp (r 14) e.script e.cap [])
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (code : WitnessCode p live m sp) (present : r 0 ≠ 0) (arguments : FetchArguments m r sp)
    (src : Transaction p live sp (r 7)) :
    ∃ vm pair main alt t, Built false p live respond sp fs vm pair main alt r f m e.script 0 e.cap t
      (some (nativeWords r ver program.length)) := by
  have fits := Program.size found
  have span := (second.access.lookup 0 (by omega)).2.2.1
  obtain ⟨vm, pair, main, alt, t, engine, array, path, ready⟩ :=
    program_ready env e observed clean push minimal on hash ordinary found stack lo hi runtime apart
      free image first second size support allocations code present src
  obtain ⟨before, out, tail, ret, last, ok⟩ :=
    ready.1.finishBuilt env stack canonical free engine array image second code (by
      rintro w ⟨⟩
      refine ⟨fun zero => ?_, arguments⟩
      have high := span.1
      have zero := congrArg BitVec.toNat zero
      change ((r 0 + 2 : Word)).toNat = 0 at zero
      rw [BitVec.toNat_add] at zero
      change ((r 0).toNat + 2) % 2 ^ 64 = 0 at zero
      omega)
  exact ⟨vm, pair, main, alt, out, before, before, path.append tail, .inl rfl, ret, last, ok⟩

end BtcLean.Impl.ISA.X86.NewEngine
