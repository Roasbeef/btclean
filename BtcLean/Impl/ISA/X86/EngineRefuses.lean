import BtcLean.Impl.ISA.X86.BuildWitnessRefuse
import BtcLean.Impl.ISA.X86.EngineRedeem
import BtcLean.Impl.ISA.X86.EngineRefusal
import BtcLean.Impl.ISA.X86.EngineWitnessUnexpected

/-!
  # btcd's NewEngine refuses a spend by the witness rule on x86-64

  Checked claims:
  * A native witness program with an input script gives error 53.
  * A witness gives error 63 if neither the locking script nor the redeem script is a
    witness program.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE readByte)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (roots withObject)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.BuildWitness (lowest)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp fs : Word} {f : Flags} {sig pk program : List UInt8} {ver i count n : Nat}

/-- The earlier theorem on an unexpected witness is a case of the refusals. -/
theorem Unexpected.refuses {script len cap : Word}
    (h : Unexpected p live respond sp fs r f m script len cap n) :
    Refuses .unexpected p live respond sp fs r f m false := by
  obtain ⟨vm, pair, main, alt, s, t, path, _, run, _, ret⟩ := h
  exact ⟨vm, pair, main, alt, s, s, t, path, .inl rfl, run, ret⟩

/-- For a native witness program and an input script that is not empty, the constructor
returns no engine and the error 53. -/
theorem refuses_native (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (observed : e.WitnessFields live n)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (on : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = true)
    (hash : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (ordinary : Script.isPayToScriptHash pk = false)
    (found : Script.witnessProgram? pk = some (ver, program)) (given : sig ≠ [])
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      ClearAt true sp vm 440 ∧ ClearAt true sp pair 48)
    (free : StackClearAt true live sp)
    (image : ParserImage p live m sp (r 14))
    (first : ParseInput p live m sp (r 14) e.script e.cap sig)
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (helpers : WitnessImage p live m sp) (box : RefusalRuntime p live respond sp fs r f m) :
    Refuses .malleated p live respond sp fs r f m false := by
  have fits := Program.size found
  have some' : word sig.length ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact given (List.eq_nil_of_length_eq_zero this)
  have room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat := by
    have low := second.access.layout.read.1
    have high := env.read.1
    have guard := image.room
    have eq := congrArg BitVec.toNat (child_top sp)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child sp).toNat + 232) % 2 ^ 64 = sp.toNat at eq
    change _ < (sp.toNat + 136) % 2 ^ 64
    omega
  obtain ⟨vm, pair, main, u, v, objects, mainCall, atAlt⟩ :=
    requestAltUnlessHash env e (.inl some') clean push
      (second.outsideHash size (by omega) (.inr ordinary)) stack lo hi first.access.guard room
      runtime apart free (first.step image env) (second.step image env) size sigOk (by omega)
      support allocations minimal
  obtain ⟨alt, s, altCall, call, data, -⟩ :=
    AtAlt.toBuild env e atAlt observed on hash ((allocations vm pair u objects).2 main v mainCall)
  obtain ⟨engine, array⟩ := apart vm pair u objects
  have path : ViaStacks p live respond sp fs vm pair main alt r f m s :=
    ⟨u, v, objects, mainCall, altCall⟩
  have ready := helpers.ready env image free engine second data
  obtain ⟨pc, top, _, thread, _, low, high, link, _, _, count, _, ptr, len, _⟩ := id call
  rw [← thread] at ready
  obtain ⟨t, run, ret⟩ := BuildWitness.refuses_native ready pc top link
    (by rw [count]; exact some') ptr (len.trans size) found low high
    (box vm pair main alt s s path (.inl rfl))
  exact ⟨vm, pair, main, alt, s, s, t, path, .inl rfl, run,
    call.refuse data env (.native free engine.clear array.clear) stack canonical ret⟩

/-- For a P2SH input whose redeem script is no witness program, the constructor returns no
engine and the error 63 if there is a witness. -/
theorem refuses_redeem (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (observed : e.WitnessFields live n) (present : 0 < n)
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
    (code : WitnessCode p live m sp) (helpers : WitnessImage p live m sp)
    (box : RefusalRuntime p live respond sp fs r f m) :
    Refuses .unexpected p live respond sp fs r f m false := by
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
  obtain ⟨pc, top, -, thread, -, low, high, dest, self, ptr, len, most, text, count, -, flag⟩ :=
    id call
  have access := deep.access env first image scanner code data.kept bound
  rw [← thread] at ready access
  have build := code.build.after data.kept
  have test := code.test.after data.kept
  have box' := helpers.box.after data.kept
  have table := helpers.table.after data.kept
  have marked : readLE s.mem (vm + 82) 1 = 1 :=
    (data.bytes.read 82 1 (by decide)).trans (by simp [opened, mark, readByte, storeLE])
  rw [ite_eq_right (Nat.ne_of_gt present)] at flag
  obtain ⟨t, run, ret⟩ := BuildWitness.refuses_unexpected ready pc top dest self ptr len most text
    (count.trans size) flag low high (by omega) plain valid absent
    ⟨build.1, build.2.1, test.1, test.2.1⟩ access (area.engine.field 82 1 (by decide)) marked
    (area.free _ _ box'.2.2.1 box'.2.2.2) (area.free _ _ table.2.2.1 table.2.2.2)
    (box vm pair main alt s s path (.inl rfl))
  exact ⟨vm, pair, main, alt, s, s, t, path, .inl rfl, run,
    call.refuse data env area stack canonical ret⟩

end BtcLean.Impl.ISA.X86.NewEngine
