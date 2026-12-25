import BtcLean.Impl.ISA.X86.BuildWitnessRedeemReturn
import BtcLean.Impl.ISA.X86.EngineProgramRejoin
import BtcLean.Impl.ISA.X86.EngineRedeemStack

/-!
  # x86-64 NewEngine for a P2SH input under the witness rule

  The witness is empty and the redeem script is no witness program. NewEngine
  sets the P2SH mark. Then buildWitnessProgram looks for a witness program in the
  locking script and in the redeem script, and finds none.

  Checked claims:
  * NewEngine passes the witness checks with the complete engine.
  * It returns the engine without a program, and a nil error.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (of_framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (roots stackStores withObject)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.BuildWitness (lowest)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp fs vm pair script len cap main alt : Word} {s : State} {f : Flags}
  {sig pk : List UInt8} {i count : Nat}

private theorem readFlags (heap : Memory) (vm : Word) :
    readLE (mark heap vm) vm 4 = readLE heap vm 4 := by
  suffices h : readLE (mark heap vm) (vm + 0) 4 = readLE heap (vm + 0) 4 by simpa using h
  simp (disch := decide) only [mark, DisjointRead.read_field]

private theorem allocated {g link ptr a b : Word} {n : Nat} {live : Word → Prop} {s t : State}
    (h : ViaStack p live respond a g b link n ptr s t) : Allocated p live a ptr (24 * n) := by
  obtain ⟨_, _, _, _, _, _, _, obj, _⟩ := h
  exact obj

/-- With both flags on, a parsed pair in a marked engine reaches the call of
buildWitnessProgram. The mark is still set. -/
theorem ParsedWith.markedBuild {n : Nat}
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (h : ParsedWith (fun heap => Marked heap vm r) p live sp fs vm pair m r e.script
      (word sig.length) e.cap s)
    (path : ViaPair p live respond sp fs vm pair r f m s) (observed : e.WitnessFields live n)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (allocations : StackAllocations p live respond sp fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (on : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = true)
    (hash : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true) :
    ∃ u main alt t, ViaPair p live respond sp fs vm pair r f m u ∧
      ViaStacks p live respond sp fs vm pair main alt r f m t ∧
      Allocated p (roots live vm pair) sp main (24 * 1003) ∧
      Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
      WitnessCall sp fs vm r e.script (word sig.length) e.cap n t ∧
      FrameData p live sp vm pair m r e.script (word sig.length) e.cap
        (opened true vm pair (word sig.length) r main alt) t.mem := by
  obtain ⟨_, u, trace, atMain⟩ := h.toMarkedMain env support minimal
  have objects := path.append trace
  obtain ⟨mainCall, next⟩ := allocations vm pair u objects
  obtain ⟨main, v, firstStack, atAlt⟩ := atMain.toAlt env support mainCall
  have enabled (a : Word) :
      (readLE (stackStores (stackStores (mark (scriptsModel vm pair (word sig.length) r) vm)
        vm 288 main 1003) vm 320 a 1000) vm 4).getLsbD 12 = true ∧
      (readLE (stackStores (stackStores (mark (scriptsModel vm pair (word sig.length) r) vm)
        vm 288 main 1003) vm 320 a 1000) vm 4).getLsbD 0 = true := by
    rw [stacks_mark, readFlags, stacksModel_flags]
    exact ⟨on, hash⟩
  obtain ⟨alt, t, secondStack, call, data⟩ :=
    atAlt.toBuild env e observed enabled (next main v firstStack)
  rw [stacks_mark] at data
  exact ⟨u, main, alt, t, objects, ⟨u, v, objects, firstStack, secondStack⟩, allocated firstStack,
    allocated secondStack, call, data⟩

/-- For a P2SH input whose redeem script is no witness program, and without a
witness, the constructor reaches its test of the program pointer. The engine is
complete. -/
theorem redeem_ready (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (observed : e.WitnessFields live 0)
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
    (absent : Script.witnessProgram? (FinalData.last sig).data = none)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (code : WitnessCode p live m sp) (src : Transaction p live sp (r 7)) :
    ∃ vm pair main alt t, Clear sp vm 440 ∧ Clear sp pair 48 ∧
      ViaStacks p live respond sp fs vm pair main alt r f m t ∧
      ReadyWith (closed true m vm pair e.script (word sig.length) e.cap r main alt)
        p live sp fs vm pair m r e.script (word sig.length) e.cap main alt t := by
  obtain ⟨vm, pair, u, pairPath, parsed, _⟩ := parseScriptsHash env e clean push active
    stack lo hi runtime engine array free image scanner first second size lock bound valid
  obtain ⟨u, main, alt, s, objects, path, one, two, call, data⟩ :=
    parsed.markedBuild e pairPath observed env support allocations minimal on active
  have ⟨w, viaObject, _⟩ := objects
  have engine := (engine vm w viaObject).clear
  have array := (array vm pair u objects).clear
  have area := deep.scratch objects engine array
  have short : pk.length < 2 ^ 64 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at lock
    rw [lock.1.1.1]
    decide
  have span := (second.access.lookup 0 (by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at lock
    rw [lock.1.1.1]
    decide)).2.2.1
  have back : Returns p s (Searched live none (lowest sp) 457 sp vm pair s) := by
    obtain ⟨pc, top, bp, thread, seg, low₀, high₀, dest, self, ptr, len, most, text, length, _,
      none⟩ := call
    have build := code.build.after data.kept
    have test := code.test.after data.kept
    have marked : readLE s.mem (vm + 82) 1 = 1 :=
      (data.bytes.read 82 1 (by decide)).trans (by simp [opened, mark, readByte, storeLE])
    obtain ⟨before, t, run, ret, last, pc', rsp, rbp, g, fs', l, h, nil, -, keep⟩ :=
      BuildWitness.returns_redeem pc top dest (by decide) self ptr len most text
        (length.trans size) none low₀ high₀ short plain valid absent
        ⟨build.1, build.2.1, test.1, test.2.1⟩
        (by rw [thread]; exact deep.access env first image scanner code data.kept bound)
        (witnessAccess second.access.layout.read env.read)
        (witnessAccess second.access.layout.write env.write)
        (data.engine.1.2.1.field 82 1 (by decide)) (area.engine.field 82 1 (by decide)) marked span
        (free _ _ second.backing second.outside.1).clear.witness
        (fun i hi => (data.kept.byte second.backing second.outside.1 hi).trans
          (second.contents i hi))
    exact ⟨before, t, run, ret, last, pc', rsp, rbp, g, fs', l.trans low₀.symm,
      h.trans high₀.symm, nil, t.mem, of_framed keep, rfl⟩
  obtain ⟨t, run, ready⟩ := call.readied (hash := true) path data back one two env src area
  exact ⟨vm, pair, main, alt, t, engine, array, run, ready.1⟩

/-- For such an input the constructor returns the engine with the P2SH mark and
without a program, and a nil error. -/
theorem returns_redeem (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (observed : e.WitnessFields live 0)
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
    (absent : Script.witnessProgram? (FinalData.last sig).data = none)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (code : WitnessCode p live m sp) (src : Transaction p live sp (r 7)) :
    ∃ vm pair main alt t, Built true p live respond sp fs vm pair main alt r f m e.script
      (word sig.length) e.cap t := by
  obtain ⟨vm, pair, main, alt, t, engine, array, path, ready⟩ :=
    redeem_ready env e observed clean push minimal on active stack lo hi runtime engine array free
      deep image scanner first second size lock bound valid plain absent support allocations
      code src
  obtain ⟨before, out, tail, ret, last, ok⟩ :=
    ReadyWith.finishBuilt (g := none) (hash := true) ready env stack canonical free engine array
      image second code nofun
  exact ⟨vm, pair, main, alt, out, before, before, path.append tail, .inl rfl, ret, last, ok⟩

end BtcLean.Impl.ISA.X86.NewEngine
