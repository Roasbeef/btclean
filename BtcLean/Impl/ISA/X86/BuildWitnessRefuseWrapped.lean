import BtcLean.Impl.ISA.X86.BuildWitnessNestedPush
import BtcLean.Impl.ISA.X86.BuildWitnessRefuse
import BtcLean.Impl.ISA.X86.FinalDataLength

/-!
  # btcd's buildWitnessProgram refuses a wrong push of a nested program on x86-64

  The redeem script is a witness program. Then the input script must be its canonical
  push. If it is not, it has another length, so the function does not compare bytes.

  Checked claims:
  * For any other input script with only pushes, the function returns error 54.
  * It keeps all protected bytes outside its 457 bytes of the stack.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {R protect : Word → Prop} {respond : State → Option State}
  {sp vm data ptr cap : Word} {bytes sig program : List UInt8} {ver : Nat} {s : State}

/-- For a P2SH input whose redeem script is a witness program, buildWitnessProgram
returns ErrWitnessMalleatedP2SH if the input script is not the direct push of the redeem
script. -/
theorem refuses_wrapped (env : Setup p protect s.mem sp (s.regs 14) vm data bytes)
    (pc : s.pc = btcdAMD64BuildWitnessProgramBase) (stack : s.regs 4 = sp)
    (dest : readLE s.mem sp 8 = btcdAMD64NewEngineBase + 1707)
    (engine : s.regs 0 = vm) (start : s.regs 3 = ptr) (size : s.regs 1 = word sig.length)
    (most : s.regs 7 = cap) (lock : s.regs 6 = data) (len : s.regs 8 = word bytes.length)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (bound : bytes.length < 2 ^ 64) (hash : Script.witnessProgram? bytes = none)
    (pushes : Script.isPushOnly sig = true)
    (found : Script.witnessProgram? (FinalData.last sig).data = some (ver, program))
    (wrong : sig ≠ UInt8.ofNat (FinalData.last sig).data.length :: (FinalData.last sig).data)
    (code : Methods p s.mem) (access : RedeemAccess p s.mem sp (s.regs 14) ptr cap sig)
    (nested : NestedCode p R sp s.mem)
    (safe : DisjointRead (lowest sp) 457 (vm + 82) 1) (marked : readLE s.mem (vm + 82) 1 = 1)
    (given : Span R ptr sig.length)
    (inner : ∀ a n, Span protect a n → DisjointRead (lowest sp) 457 a n → Span R a n)
    (boxAway : DisjointRead (lowest sp) 457 btcdAMD64ConvTBase btcdAMD64ConvT.size)
    (boxKept : Span R btcdAMD64ConvTBase btcdAMD64ConvT.size)
    (tableAway : DisjointRead (lowest sp) 457 btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)
    (runtime : ∀ k, k + (FinalData.last sig).data.length ≤ sig.length →
      (FinalData.last sig).data = (sig.drop k).take (FinalData.last sig).data.length →
      CanonicalPush.Runtime p (helperLive R sp) respond (pushFrame sp) (s.regs 14) s.fsBase
        (ptr + word k) (FinalData.last sig).data.length s ∧
      ∀ u, CanonicalPush.Via p respond (pushFrame sp) (s.regs 14) s.fsBase (ptr + word k)
        (FinalData.last sig).data.length s u → NewEngine.Runtime p respond protect u) :
    ∃ u t k, k + (FinalData.last sig).data.length ≤ sig.length ∧
      CanonicalPush.Via p respond (pushFrame sp) (s.regs 14) s.fsBase (ptr + word k)
        (FinalData.last sig).data.length s u ∧
      ViaRefused .wrapped p protect respond u t ∧
      Refused .wrapped p protect sp (lowest sp) 457 s t := by
  have few := Program.size found
  have some' : sig ≠ [] := by
    rintro rfl
    simp [FinalData.last, Script.Token.readAll] at few
  obtain ⟨u, k, c, ⟨inside, place⟩, -, via, thread, seg, here, top, low, high, count, nil, -, -,
      same, kept, -⟩ :=
    pushes_nested pc stack dest engine start size most lock len lo hi bound hash some' pushes rfl
      found code access nested env.read env.write safe env.marker marked env.script env.outside
      env.contents given fun k inside place => (runtime k inside place).1
  have now := nested.after same
  have framed : Preserved protect (lowest sp) 457 s.mem u.mem := fun a n alive gap =>
    same a n (inner a n alive gap) gap
  have short : sig.length < 2 ^ 64 := Nat.lt_trans access.short (by decide)
  obtain ⟨_, call, path, req⟩ := refuseLength (f := u.flags) (fs := u.fsBase) now.build.1
    env.method env.read env.write top nil kept.size (by
      rw [count]
      intro eq
      have := congrArg BitVec.toNat eq
      rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt short] at this
      exact wrong (FinalData.last_push pushes (by rintro nil; simp [nil] at few) this.symm))
    low high
  rw [thread, seg] at req
  rw [← here] at path
  obtain ⟨t, tail, done⟩ := req.finish env ((runtime k inside place).2 u via) path framed
    (fun _ _ => lowest_frame) kept.saved kept.dest now.build.1
    (same.mapped boxKept boxAway env.box) (framed.mapped env.itab tableAway env.table)
  exact ⟨u, t, k, inside, via, tail, done⟩

end BtcLean.Impl.ISA.X86.BuildWitness
