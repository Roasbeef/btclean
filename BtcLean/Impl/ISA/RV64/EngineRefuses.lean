import BtcLean.Impl.ISA.RV64.BuildWitnessRefuse
import BtcLean.Impl.ISA.RV64.EngineRefusal

/-!
  # NewEngine refuses spends by the witness rule on RV64

  Checked claims:
  * For an output with a witness program, the constructor returns no engine and
    ErrWitnessMalleated if the input script is not empty.
  * For a P2SH input whose redeem script is no witness program, it returns no engine and
    ErrWitnessUnexpected if there is a witness.
  * For a P2SH input whose redeem script is a witness program, it returns no engine and
    ErrWitnessMalleatedP2SH if the input script is not the direct push of the redeem script.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.FinalToken (last)
open BtcLean.Impl.ISA.RV64.BuildWitness (frame)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp : Word} {sig pk program : List UInt8} {ver i count n : Nat}

/-- For a native witness program and an input script that is not empty, the constructor
returns no engine and ErrWitnessMalleated. -/
theorem refuses_native (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (observed : e.WitnessFields live n)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (on : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (hash : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (ordinary : Script.isPayToScriptHash pk = false)
    (found : Script.witnessProgram? pk = some (ver, program)) (given : sig ≠ [])
    (stack : r 2 = sp + 200) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : Objects p live respond sp r m)
    (apart : ∀ vm pair t, ViaPair p live respond sp vm pair r m t →
      Clear sp vm 440 ∧ Clear sp pair 48)
    (free : StackClear live sp) (image : ParserImage p live m sp (r 27))
    (first : ParseInput p live m sp (r 27) e.script e.cap sig)
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (helper : BuildWitness.Image p live m sp) (box : RefusalRuntime p live respond sp r m)
    (even : r 1 &&& ~~~1 = r 1) :
    Refuses .malleated p live respond sp r m false := by
  have fits := Program.size found
  have some' : word sig.length ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact given (List.eq_nil_of_length_eq_zero this)
  obtain ⟨vm, pair, u, objects, atMain⟩ :=
    parseUnlessHash env e (.inl some') clean push (.inr ordinary) stack guard room runtime apart
      free image first second size sigOk (by omega) support minimal
  obtain ⟨mainCall, next⟩ := allocations vm pair u objects
  obtain ⟨main, v, firstStack, atAlt⟩ := atMain.toAlt env support mainCall
  obtain ⟨alt, s, secondStack, called⟩ :=
    AtAlt.toBuild e atAlt env on hash observed (next main v firstStack)
  have path : ViaStacks p live respond sp vm pair main alt r m s :=
    ⟨u, v, objects, firstStack, secondStack⟩
  obtain ⟨entry, link, top, tls, _, _, unlocked, _, ptr, len, _, bit, _, saved, _, kept⟩ := called
  obtain ⟨t, run, ret⟩ :=
    BuildWitness.refuses_native (present := decide (n ≠ 0)) env image second helper free kept entry
      top tls (by rw [link]; decide) (by rw [unlocked]; exact some') ptr (len.trans size)
      (by rw [bit]; simp) found (box vm pair main alt s s path (.inl rfl))
  exact ⟨vm, pair, main, alt, s, s, t, path, .inl rfl, run,
    refuse env stack even link tls saved kept
      (fun _ _ alive gap => BuildWitness.separate (free _ _ alive gap)) ret⟩

/-- For a P2SH input whose redeem script is no witness program, the constructor returns no
engine and ErrWitnessUnexpected if there is a witness. -/
theorem refuses_redeem (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (observed : e.WitnessFields live n) (present : 0 < n)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (on : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (active : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (stack : r 2 = sp + 200) (runtime : Objects p live respond sp r m)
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
    (absent : Script.witnessProgram? (last sig).data = none)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (helper : BuildWitness.Image p live m sp)
    (code : LoadedText p live sp m btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData)
    (box : RefusalRuntime p live respond sp r m) (even : r 1 &&& ~~~1 = r 1) :
    Refuses .unexpected p live respond sp r m false := by
  obtain ⟨vm, pair, u, pairPath, parsed, _⟩ := parseScriptsHash env e clean push active
    stack runtime engine array free image scanner first second size lock bound valid
  obtain ⟨u, main, alt, s, objects, path, -, -, call, data⟩ :=
    parsed.markedBuild e pairPath observed env support allocations minimal on active
  have ⟨w, viaObject, _⟩ := objects
  have area := deep.scratch objects (engine vm w viaObject) (array vm pair u objects)
  obtain ⟨pc, link, top, tls, dst, unlock, sigSize, sigCap, ptr, len, _, bit⟩ := call
  obtain ⟨-, -, -, -, -, short, span, outside, contents⟩ :=
    BuildWitness.testResources env image second free data.kept top tls
  have marked : readLE s.mem (vm + 82) 1 = 1 :=
    (data.bytes.read 82 1 (by decide)).trans (by simp [mark, readByte, storeLE])
  rw [ite_eq_right (Nat.ne_of_gt present)] at bit
  obtain ⟨t, run, ret⟩ :=
    BuildWitness.refuses_unexpected (respond := respond) env (helper.after data.kept) pc top sigSize
      (len.trans size) bit (by rw [link]; decide +kernel) short plain valid absent
      (by rw [tls, unlock, sigCap]; exact deep.access env first image scanner code data.kept bound)
      (by rw [dst]; exact ⟨Nat.mod_one _, data.engine.1.2.1.field 82 1 (by decide)⟩)
      (by rw [dst]; exact area.engine.field 82 1 (by decide)) (by rw [dst]; exact marked)
      (by rwa [ptr]) (by rwa [ptr]) (by rwa [ptr]) area.free
      (box vm pair main alt s s path (.inl rfl))
  exact ⟨vm, pair, main, alt, s, s, t, path, .inl rfl, run,
    refuse env stack even link tls (by simpa using data.saved.link) data.kept area.free ret⟩

/-- For a P2SH input whose redeem script is a witness program, the constructor returns no
engine and ErrWitnessMalleatedP2SH if the input script is not the direct push of the redeem
script. -/
theorem refuses_nested (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (observed : e.WitnessFields live n)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (on : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (active : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (stack : r 2 = sp + 200) (runtime : Objects p live respond sp r m)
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
    (wrong : sig ≠ UInt8.ofNat (last sig).data.length :: (last sig).data)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (helper : BuildWitness.Image p live m sp) (native : BuildWitness.NativeImage p live m sp)
    (code : LoadedText p live sp m btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData)
    (more : PushCode p live m sp)
    (answers : ∀ k, k + (last sig).data.length ≤ sig.length →
      (last sig).data = (sig.drop k).take (last sig).data.length →
      PushRuntime p live respond sp r m (e.script + word k) (last sig).data.length)
    (box : RefusalRuntime p live respond sp r m) (even : r 1 &&& ~~~1 = r 1) :
    Refuses .wrapped p live respond sp r m false := by
  obtain ⟨vm, pair, u, pairPath, parsed, _⟩ := parseScriptsHash env e clean push active
    stack runtime engine array free image scanner first second size lock bound valid
  obtain ⟨u, main, alt, s, objects, path, -, -, call, data⟩ :=
    parsed.markedBuild e pairPath observed env support allocations minimal on active
  have ⟨w, viaObject, _⟩ := objects
  have area := deep.scratch objects (engine vm w viaObject) (array vm pair u objects)
  have few := Program.size found
  obtain ⟨pc, link, top, tls, dst, unlock, sigSize, sigCap, ptr, len, _, bit⟩ := call
  obtain ⟨-, -, -, -, -, short, span, outside, contents⟩ :=
    BuildWitness.testResources env image second free data.kept top tls
  have marked : readLE s.mem (vm + 82) 1 = 1 :=
    (data.bytes.read 82 1 (by decide)).trans (by simp [mark, readByte, storeLE])
  have asked (k : Nat) (u : State) (via : CanonicalPush.Via p respond
      (BuildWitness.pushFrame (frame sp)) (s.regs 27) (s.regs 11 + word k)
        (last sig).data.length s u) : Rest p respond sp r s u :=
    .inr ⟨s.regs 11 + word k, (last sig).data.length, few.2, by rw [tls] at via; exact via⟩
  obtain ⟨u, t, k, -, via, run, ret⟩ :=
    BuildWitness.refuses_wrapped (R := roots live vm pair) (respond := respond) env
      (helper.after data.kept) pc top sigSize (len.trans size) (by rw [bit]; split <;> rfl)
      (by rw [link]; decide +kernel) short plain valid found wrong
      (by rw [tls, unlock, sigCap]; exact deep.access env first image scanner code data.kept bound)
      (more.nested env native deep data.kept)
      (by rw [dst]; exact ⟨Nat.mod_one _, data.engine.1.2.1.field 82 1 (by decide)⟩)
      (by rw [dst]; exact area.engine.field 82 1 (by decide)) (by rw [dst]; exact marked)
      (by rwa [ptr]) (by rwa [ptr]) (by rwa [ptr])
      (by rw [unlock]; exact first.backing.mono fun _ mine => .inl (.inl mine))
      (fun _ mine => .inl (.inl mine)) area.free
      (fun k inside place => ⟨by
          rw [tls, unlock]
          exact answers k inside place vm pair main alt s path,
        fun u via => box vm pair main alt s u path (asked k u via)⟩)
  exact ⟨vm, pair, main, alt, s, u, t, path, asked k u via, run, refuse env stack even link tls
    (by simpa using data.saved.link) data.kept area.free ret⟩

end BtcLean.Impl.ISA.RV64.NewEngine
