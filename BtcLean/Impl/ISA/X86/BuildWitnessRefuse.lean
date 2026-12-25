import BtcLean.Impl.ISA.X86.BuildWitnessNative
import BtcLean.Impl.ISA.X86.BuildWitnessRedeemReturn
import BtcLean.Impl.ISA.X86.BuildWitnessRefuseCode

/-!
  # btcd's buildWitnessProgram refuses a spend without a push of a program on x86-64

  Two refusals do not need the canonical push. A native witness program does not allow
  an input script, and a witness needs a witness program.

  Checked claims:
  * For a native witness program with an input script, the function returns error 53.
  * For a P2SH input with a witness and a redeem script that is no witness program, the
    function returns error 63.
  * The function keeps all protected bytes outside its stack area.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved of_framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {protect : Word → Prop} {respond : State → Option State}
  {sp vm data ptr cap : Word} {bytes sig program : List UInt8} {ver : Nat} {s : State}

/-- The frame of the function is in its stack area. -/
theorem lowest_frame {a : Word} {n : Nat} (gap : DisjointRead (lowest sp) 457 a n) :
    DisjointRead (frame sp) 161 a n := by
  have := gap.storeField 296 161 (by decide)
  rwa [show lowest sp + BitVec.ofNat 64 296 = frame sp from (lowest_at sp).2.1] at this

/-- For a native witness program with an input script, buildWitnessProgram returns
ErrWitnessMalleated. -/
theorem refuses_native (env : Setup p protect s.mem sp (s.regs 14) vm data bytes)
    (pc : s.pc = btcdAMD64BuildWitnessProgramBase) (stack : s.regs 4 = sp)
    (dest : readLE s.mem sp 8 = btcdAMD64NewEngineBase + 1707)
    (given : s.regs 1 ≠ 0) (lock : s.regs 6 = data) (len : s.regs 8 = word bytes.length)
    (found : Script.witnessProgram? bytes = some (ver, program))
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (runtime : NewEngine.Runtime p respond protect s) :
    ∃ t, ViaRefused .malleated p protect respond s t ∧
      Refused .malleated p protect sp (frame sp) 161 s t := by
  obtain ⟨_, ⟨_, args, fl, heap, _⟩, first, ⟨rfl, top, -, tg, rfl, low, high, addr, length, _,
      keep, back, saved, link₀, -, -⟩, -, count, -⟩ :=
    callCheckSlots (fs := s.fsBase) (f := s.flags) (b := (s.regs 10).truncate 8) env.build
      env.method env.write (stack.trans (link sp).symm) env.guard (by rw [link]; exact env.room) rfl
  dsimp only at top tg low high addr length keep back saved link₀ count
  have same : (⟨btcdAMD64BuildWitnessProgramBase, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s :=
    by rw [← pc]
  rw [same] at first
  have clear := textAway env.write env.test
  have slot : UserSpan p.readable (frame sp) 8 := by simpa using env.read.field 0 8 (by decide)
  obtain ⟨_, ⟨_, args, fl, mem, _⟩, body, _, step, addr', top', _, tg', rfl, lo', hi', yes, rfl⟩ :=
    Program.isProgram (f := fl) (fs := s.fsBase) (keep.mapped clear env.check) env.test
      (clear.storeField 8 8 (by decide)) (env.write.field 8 8 (by decide)) top slot
      (by rw [back]; decide) (addr.trans lock) (length.trans len) env.script
      (env.outside.storeField 8 8 (by decide))
      (fun i hi => (keep.byte env.outside hi).trans (env.contents i hi)) found
  dsimp only at addr' top' tg' lo' hi' yes
  rw [back] at addr'
  subst addr'
  have now : Framed s.mem (storeLE 8 heap (frame sp + 8) data) (frame sp) 161 :=
    Framed.write (by decide) keep
  have size : readLE (storeLE 8 heap (frame sp + 8) data) (frame sp + 120#64) 8 = s.regs 1 :=
    (DisjointRead.read_store (DisjointRead.atOffsets _ (by decide)) ..).trans count
  have base : readLE (storeLE 8 heap (frame sp + 8) data) (frame sp + 88) 8 = s.regs 5 :=
    (DisjointRead.read_store (DisjointRead.atOffsets _ (by decide)) ..).trans saved
  have address : readLE (storeLE 8 heap (frame sp + 8) data) (frame sp + 96) 8 =
      btcdAMD64NewEngineBase + 1707 :=
    (DisjointRead.read_store (DisjointRead.atOffsets _ (by decide)) ..).trans
      (link₀.trans (by rw [link]; exact dest))
  have own := textAway env.write env.method
  obtain ⟨_, call, path, req⟩ := refuseNative (f := fl) (fs := s.fsBase) (now.mapped own env.build)
    env.method env.read env.write top' yes
    (by rw [size]; exact given) (lo'.trans (low.trans lo))
    (hi'.trans (high.trans hi))
  rw [tg'.trans tg] at req
  exact req.finish env runtime (first.trans ((body.tail step).trans path))
    (of_framed now) (fun _ _ gap => gap)
    base address (now.mapped own env.build)
    (now.mapped (textAway env.write env.convert) env.box) (now.mapped env.tableAway env.table)

/-- For a P2SH input with a witness, buildWitnessProgram returns ErrWitnessUnexpected if
the last push of the input script is no witness program. -/
theorem refuses_unexpected (env : Setup p protect s.mem sp (s.regs 14) vm data bytes)
    (pc : s.pc = btcdAMD64BuildWitnessProgramBase) (stack : s.regs 4 = sp)
    (dest : readLE s.mem sp 8 = btcdAMD64NewEngineBase + 1707)
    (engine : s.regs 0 = vm) (start : s.regs 3 = ptr) (size : s.regs 1 = word sig.length)
    (most : s.regs 7 = cap) (lock : s.regs 6 = data) (len : s.regs 8 = word bytes.length)
    (witness : (s.regs 10).truncate 8 = 1) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (bound : bytes.length < 2 ^ 64) (hash : Script.witnessProgram? bytes = none)
    (pushes : Script.isPushOnly sig = true)
    (absent : Script.witnessProgram? (FinalData.last sig).data = none)
    (code : Methods p s.mem) (access : RedeemAccess p s.mem sp (s.regs 14) ptr cap sig)
    (safe : DisjointRead (lowest sp) 457 (vm + 82) 1) (marked : readLE s.mem (vm + 82) 1 = 1)
    (boxAway : DisjointRead (lowest sp) 457 btcdAMD64ConvTBase btcdAMD64ConvT.size)
    (tableAway : DisjointRead (lowest sp) 457 btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)
    (runtime : NewEngine.Runtime p respond protect s) :
    ∃ t, ViaRefused .unexpected p protect respond s t ∧
      Refused .unexpected p protect sp (lowest sp) 457 s t := by
  obtain ⟨v, heap, run, opening, ⟨here, ⟨top, thread, seg, low, high⟩, framed, kept⟩, zero⟩ :=
    misses pc stack dest engine start size most lock len lo hi bound hash pushes absent code access
      env.read env.write env.marker safe marked env.script env.outside env.contents
  have all : Framed s.mem v.mem (lowest sp) 457 := fun a n gap =>
    (low_framed framed a n gap).trans (opening a n gap)
  have now := code.after access.write all
  obtain ⟨_, call, path, req⟩ := refuseWitness (f := v.flags) (fs := v.fsBase) now.build now.method
    env.read env.write top zero (by rw [kept.empty, witness]; decide) low high
  rw [← here] at path
  rw [thread, seg] at req
  exact req.finish env runtime (run.trans path) (of_framed all) (fun _ _ => lowest_frame)
    kept.saved kept.dest now.build (all.mapped boxAway env.box) (all.mapped tableAway env.table)

end BtcLean.Impl.ISA.X86.BuildWitness
