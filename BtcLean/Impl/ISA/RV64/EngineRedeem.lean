import BtcLean.Impl.ISA.RV64.EnginePushComplete
import BtcLean.Impl.ISA.RV64.EngineRedeemStack
import BtcLean.Impl.ISA.RV64.EngineWitnessSetupCall

/-!
# btcd's NewEngine on RV64 for a P2SH input under the witness rule

With the witness rule on, btcd's `NewEngine` looks for a witness program in the redeem
script of a P2SH input.

Checked claims:

* `AtAltWith.toWitnessCall`: for each engine model with both flags on, the constructor
  calls `buildWitnessProgram`.
* `ParsedWith.markedBuild`: it does so for a P2SH output, and the P2SH mark is set.
* `returns_redeem`: if the redeem script is no witness program and the input has no
  witness, the constructor returns the marked engine and a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.BuildWitness (frame)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp vm pair script len cap main alt : Word} {s : State}
  {sig pk : List UInt8} {i count n k : Nat} {model : Memory}

private theorem readFlags (heap : Memory) (vm : Word) :
    readLE (mark heap vm) vm 4 = readLE heap vm 4 := by
  suffices h : readLE (mark heap vm) (vm + 0) 4 = readLE heap (vm + 0) 4 by simpa using h
  simp (disch := decide) only [mark, DisjointRead.read_field]

/-- The arguments of `buildWitnessProgram`. -/
def BuildCall (sp vm : Word) (r : Nat → Word) (script len cap : Word) (n : Nat) (s : State) :
    Prop :=
  s.pc = btcdRV64BuildWitnessProgramBase ∧ s.regs 1 = btcdRV64NewEngineBase + 1278 ∧
  s.regs 2 = sp ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm ∧ s.regs 11 = script ∧
  s.regs 12 = len ∧ s.regs 13 = cap ∧ s.regs 14 = r 10 ∧ s.regs 15 = r 11 ∧
  s.regs 16 = r 12 ∧ s.regs 17 = (if n = 0 then 0 else 1)

/-- After the alternate stack is allocated, the two flags select the call of
`buildWitnessProgram`. The engine is any model. -/
theorem AtAltWith.toWitnessCall
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count k)
    (h : AtAltWith model p live sp vm pair m r e.script (word k) e.cap main s)
    (env : Setup p live sp m) (observed : e.WitnessFields live n)
    (flags : ∀ a, readLE (stackStores model vm 320 a 1000) vm 4 &&& 4096 ≠ 0 ∧
      readLE (stackStores model vm 320 a 1000) vm 4 &&& 1 ≠ 0)
    (runtime : StackRuntime p (withObject (roots live vm pair) main (24 * 1003))
      respond s sp (r 27) (btcdRV64NewEngineBase + 1160) 1000) :
    ∃ alt t, ViaStack p (withObject (roots live vm pair) main (24 * 1003)) respond sp (r 27)
      (btcdRV64NewEngineBase + 1160) 1000 alt s t ∧
      BuildCall sp vm r e.script (word k) e.cap n t ∧
      Allocated p (roots live vm pair) sp main (24 * 1003) ∧
      Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
      FrameData p live sp vm pair m r e.script (word k) e.cap
        (stackStores model vm 320 alt 1000) t.mem := by
  obtain ⟨alt, ⟨pc, regs, heap⟩, via, dest, top, thread, ptr, first, second, now⟩ :=
    AtAltWith.toWitness h env runtime
  dsimp only at dest top thread ptr now
  subst pc
  have image := (env.after now.kept).engine
  have flag : DataAccess p.readable vm 4 := by
    simpa using Spend.rvSlot (off := 0) (n := 4) now.engine.1.2.1 now.engine.2.2.1
      (by decide) (by decide) (by decide)
  have same : readLE heap vm 4 = readLE (stackStores model vm 320 alt 1000) vm 4 := by
    simpa using now.bytes.read 0 4 (by decide)
  obtain ⟨t, run, entry, link, stack, tls, dst, sig, size, cap, pk, pkSize, pkCap, bit, mem⟩ :=
    callWitness image.1 image.2.1 flag (by rw [same]; exact (flags alt).1)
      (by rw [same]; exact (flags alt).2) ptr top env.read env.aligned e observed now.kept now.saved
  obtain ⟨u, v, initial, call, answer, back, result, alloc, trace⟩ := via
  exact ⟨alt, t, ⟨u, v, initial, call, answer, back, result, alloc, trace.trans run⟩,
    ⟨entry, link, stack, tls.trans thread, dst, sig, size, cap, pk, pkSize, pkCap, bit⟩,
    first, second, by rw [mem]; exact now⟩

/-- With both flags on, a parsed pair in a marked engine reaches the call of
`buildWitnessProgram`. The mark is still set. -/
theorem ParsedWith.markedBuild
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (h : ParsedWith (fun heap => Marked heap vm r) p live sp vm pair m r e.script
      (word sig.length) e.cap s)
    (path : ViaPair p live respond sp vm pair r m s) (observed : e.WitnessFields live n)
    (env : Setup p live sp m) (support : StackSetup p live sp m)
    (allocations : StackAllocations p live respond sp r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (on : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (hash : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0) :
    ∃ u main alt t, ViaPair p live respond sp vm pair r m u ∧
      ViaStacks p live respond sp vm pair main alt r m t ∧
      Allocated p (roots live vm pair) sp main (24 * 1003) ∧
      Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
      BuildCall sp vm r e.script (word sig.length) e.cap n t ∧
      FrameData p live sp vm pair m r e.script (word sig.length) e.cap
        (mark (stacksModel vm pair (word sig.length) r main alt) vm) t.mem := by
  obtain ⟨u, trace, atMain⟩ := h.toMarkedMain env support minimal
  have objects := path.append trace
  obtain ⟨mainCall, next⟩ := allocations vm pair u objects
  obtain ⟨main, v, firstStack, atAlt⟩ := atMain.toAlt env support mainCall
  have enabled (a : Word) :
      readLE (stackStores (stackStores (mark (scriptsModel vm pair (word sig.length) r) vm)
        vm 288 main 1003) vm 320 a 1000) vm 4 &&& 4096 ≠ 0 ∧
      readLE (stackStores (stackStores (mark (scriptsModel vm pair (word sig.length) r) vm)
        vm 288 main 1003) vm 320 a 1000) vm 4 &&& 1 ≠ 0 := by
    rw [stacks_mark, readFlags, stacksModel_flags]
    exact ⟨on, hash⟩
  obtain ⟨alt, t, secondStack, call, one, two, data⟩ :=
    AtAltWith.toWitnessCall e atAlt env observed enabled (next main v firstStack)
  rw [stacks_mark] at data
  exact ⟨u, main, alt, t, objects, ⟨u, v, objects, firstStack, secondStack⟩, one, two, call, data⟩

/-- For a P2SH input whose redeem script is no witness program, and without a witness,
the constructor returns the engine with the P2SH mark and a nil error. -/
theorem returns_redeem (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (observed : e.WitnessFields live 0)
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
    (absent : Script.witnessProgram? (FinalToken.last sig).data = none)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (helper : BuildWitness.CheckImage p live m sp)
    (code : Loaded live sp m btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData
      (TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size))
    (src : Transaction p live sp (r 13)) (even : r 1 &&& ~~~1 = r 1) :
    ∃ vm pair main alt t, ReturnedHash p live respond sp vm pair main alt r m
      e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, u, pairPath, parsed, _⟩ := parseScriptsHash env e clean push active
    stack runtime engine array free image scanner first second size lock bound valid
  obtain ⟨u, main, alt, s, objects, path, one, two, call, data⟩ :=
    parsed.markedBuild e pairPath observed env support allocations minimal on active
  have ⟨w, viaObject, _⟩ := objects
  have area := deep.scratch objects (engine vm w viaObject) (array vm pair u objects)
  obtain ⟨pc, link, top, tls, dst, unlock, sigSize, sigCap, ptr, len, _, bit⟩ := call
  obtain ⟨read, write, aligned, guard, room, short, span, outside, contents⟩ :=
    BuildWitness.testResources env image second free data.kept top tls
  have marked : readLE s.mem (vm + 82) 1 = 1 :=
    (data.bytes.read 82 1 (by decide)).trans (by simp [mark, readByte, storeLE])
  have build := helper.1.after data.kept
  have test := helper.2.after data.kept
  obtain ⟨before, ⟨_, regs, out⟩, trace, _, last, back, rsp, g, nil, _, keep, old⟩ :=
    BuildWitness.returns_redeem (s := s) (sp := frame sp) (sig := sig) (bytes := pk) pc
      (top.trans (BuildWitness.caller sp).symm) sigSize (len.trans size) bit
      (by rw [link]; decide +kernel) short plain valid absent
      ⟨⟨build.1, build.2.1⟩, test.1, test.2.1⟩
      (by rw [tls, unlock, sigCap]; exact deep.access env first image scanner code data.kept bound)
      (by rw [dst]; exact ⟨Nat.mod_one _, data.engine.1.2.1.field 82 1 (by decide)⟩)
      (by rw [dst]; exact area.engine.field 82 1 (by decide)) (by rw [dst]; exact marked)
      (by rwa [ptr]) (by rwa [ptr]) (by rwa [ptr])
  dsimp only at back rsp g nil keep old
  rw [link] at back
  rw [BuildWitness.caller] at rsp old
  subst back
  have now := data.afterScratch area keep old
  have loaded := (env.after now.kept).engine
  obtain ⟨t, run, dest, stack', tg, reg, same⟩ :=
    resumeWitness loaded.1 loaded.2.1 env.read env.aligned rsp nil now.vmSlot
  have start : AtTokenizerWith (mark (stacksModel vm pair (word sig.length) r main alt) vm)
      p live sp vm pair m r e.script (word sig.length) e.cap main alt t :=
    ⟨dest, stack', tg.trans (g.trans tls), reg, one, two, by rw [same]; exact now⟩
  obtain ⟨before, t, run', ret, last', ok⟩ := start.finishHash env src stack even
  exact ⟨vm, pair, main, alt, t, before,
    path.append ((trace.tail last).trans (run.trans run')), ret, last', ok, ok.marker⟩

end BtcLean.Impl.ISA.RV64.NewEngine
