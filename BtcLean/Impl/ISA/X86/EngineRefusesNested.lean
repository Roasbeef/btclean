import BtcLean.Impl.ISA.X86.BuildWitnessRefuseWrapped
import BtcLean.Impl.ISA.X86.EngineNested
import BtcLean.Impl.ISA.X86.EngineRefusal

/-!
  # btcd's NewEngine refuses a wrong push of a nested program on x86-64

  Checked claims:
  * If the redeem script is a witness program and the input script is not its canonical
    push, then NewEngine returns no engine and the error 54.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (roots withObject)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.BuildWitness (lowest frame)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp fs vm pair a : Word} {f : Flags} {sig pk program : List UInt8}
  {ver i count n : Nat}

/-- Outside the stack area of the witness helper, its own saved words do not count. -/
private theorem inner (alive : Span (witnessLive live sp) a n)
    (gap : DisjointRead (lowest sp) 457 a n) : Span (roots live vm pair) a n := by
  refine ⟨alive.1, fun i hi => .inl (.inl ?_)⟩
  rcases alive.2 i hi with mine | ⟨c, few, eq⟩
  · exact mine
  have far := gap i hi
  have top : frame sp + 88 = lowest sp + 384 := by
    rw [← (BuildWitness.lowest_at sp).2.1, BitVec.add_assoc]
    rfl
  rw [eq, top, BitVec.add_assoc, BitVec.add_comm (lowest sp), BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat] at far
  change 457 ≤ (384 + _) % 2 ^ 64 at far
  omega

/-- For a P2SH input whose redeem script is a witness program, the constructor returns no
engine and the error 54 if the input script is not the direct push of the redeem
script. -/
theorem refuses_nested (env : Setup p live sp m)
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
    (wrong : sig ≠ UInt8.ofNat (FinalData.last sig).data.length :: (FinalData.last sig).data)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (code : WitnessCode p live m sp) (helpers : WitnessImage p live m sp)
    (more : PushCode p live m sp)
    (answers : ∀ k, k + (FinalData.last sig).data.length ≤ sig.length →
      (FinalData.last sig).data = (sig.drop k).take (FinalData.last sig).data.length →
      PushRuntime p live respond sp fs r f m (e.script + word k) (FinalData.last sig).data.length)
    (box : RefusalRuntime p live respond sp fs r f m) :
    Refuses .wrapped p live respond sp fs r f m false := by
  obtain ⟨vm, pair, u, pairPath, parsed, _⟩ := parseScriptsHash env e clean push active
    stack lo hi runtime engine array free image scanner first second size lock bound valid
  obtain ⟨u, main, alt, s, objects, path, -, -, call, data⟩ :=
    parsed.markedBuild e pairPath observed env support allocations minimal on active
  have ⟨w, viaObject, _⟩ := objects
  have clearAt := engine vm w viaObject
  have area := deep.scratch objects clearAt.clear (array vm pair u objects).clear
  have length : pk.length = 23 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at lock
    exact lock.1.1.1
  have ready := helpers.ready env image free clearAt second data
  obtain ⟨pc, top, -, thread, seg, low, high, dest, self, ptr, len, most, text, count, -, -⟩ :=
    id call
  have access := deep.access env first image scanner code data.kept bound
  rw [← thread] at ready access
  have build := code.build.after data.kept
  have test := code.test.after data.kept
  have box' := helpers.box.after data.kept
  have table := helpers.table.after data.kept
  have marked : readLE s.mem (vm + 82) 1 = 1 :=
    (data.bytes.read 82 1 (by decide)).trans (by simp [opened, mark, readByte, storeLE])
  have few := Program.size found
  have rest (k : Nat) (u : State) (via : CanonicalPush.Via p respond (BuildWitness.pushFrame sp)
      (s.regs 14) s.fsBase (e.script + word k) (FinalData.last sig).data.length s u) :
      Rest p respond s u := .inr ⟨_, _, _, _, _, by omega, via⟩
  obtain ⟨u, t, k, -, via, run, ret⟩ := BuildWitness.refuses_wrapped
    (R := roots live vm pair) (respond := respond) ready pc top dest self ptr len most text
    (count.trans size) low high (by omega) plain valid found wrong
    ⟨build.1, build.2.1, test.1, test.2.1⟩ access (more.nested env code deep data.kept)
    (area.engine.field 82 1 (by decide)) marked
    (first.backing.mono fun _ mine => .inl (.inl mine)) (fun _ _ => inner)
    (area.free _ _ box'.2.2.1 box'.2.2.2) (box'.2.2.1.mono fun _ mine => .inl (.inl mine))
    (area.free _ _ table.2.2.1 table.2.2.2)
    (fun k inside place => ⟨by
        rw [thread, seg]
        exact answers k inside place vm pair main alt s path,
      fun u via => box vm pair main alt s u path (rest k u via)⟩)
  exact ⟨vm, pair, main, alt, s, u, t, path, rest k u via, run,
    call.refuse data env area stack canonical ret⟩

end BtcLean.Impl.ISA.X86.NewEngine
