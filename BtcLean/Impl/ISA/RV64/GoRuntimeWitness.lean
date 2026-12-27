import BtcLean.Impl.ISA.RV64.GoRuntimeCalls
import BtcLean.Impl.ISA.RV64.ProgramScriptRun
import BtcLean.Impl.ISA.RV64.SteadyCache

/-!
  # One library meets the contracts of a P2WPKH spend on RV64

  The theorems about btcd's P2WPKH path assume contracts for more library
  calls. The library of simple functions meets them too.

  Checked claims:
  * The library serves the calls of payToPubKeyHashScript.
  * It keeps the cache of type assertions valid.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {m : Memory}
  {s : State} {depth fee : Nat} {d : Word} {msg input : List UInt8}

/-- Every reply keeps the cache valid. -/
theorem steady (u : Usable p A) : SteadyCache p (library A) A.strict where
  records x mine := u.2.2 x mine
  reply s t _ reply cached := by
    obtain ⟨rfl, -, same | valid⟩ := reply
    · exact cached.same same
    · exact GoBump.cached_strict.mpr ((A.settled (p := p) (m := (plan A s).2.mem)
        (k := A.used (plan A s).2.mem) u.1).1.same valid)

/-- newobject returns three bytes. -/
theorem header (u : Usable p A) : MakesHeader p (library A) A.strict depth := by
  intro I start s e type _ _ room
  have eq := plan_object (A := A) (n := 3) e.pc (by rw [type]; decide)
  obtain ⟨-, read, write, fresh, live, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 8)]) u room fun _ => 0
  exact answerTake eq room ⟨⟨rfl, rfl, rfl⟩, ⟨read, write, fresh, live⟩, effect⟩

/-- growslice moves the three bytes. -/
theorem lengthens (u : Usable p A) : GrowsHeader p (library A) A.strict depth := by
  intro I start s e size _ _ type _ _ _ room
  have eq : plan A s = (24, ret s (A.top s.mem) 23 24
      (A.take s.mem 24 fun i => s.mem (s.regs 10 + word i))) := by
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 4 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, ite_eq_left type, size]
    rfl
  obtain ⟨-, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 40)]) u room
      fun i => s.mem (s.regs 10 + word i)
  exact answerTake eq room ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, ⟨read, write, fresh, live⟩,
    fun i hi => bytes i (by omega), effect⟩

/-- growsliceBuf moves the 23 bytes to the buffer. -/
theorem buffers : GrowsBuffer p (library A) A.strict depth := by
  intro I start s off e _ _ _ _ buffer _ _ _ _ _
  have frame := LegacyBuffer.move_frame s.mem (s.regs 2 + word off) (s.regs 10) 23
  have writes : Changes [(s.regs 2 + word off, 32)] s.mem
      (LegacyBuffer.move s.mem (s.regs 2 + word off) (s.regs 10) 23) :=
    Changes.framed (fun a n gap => frame a n fun j hj =>
      (show 23 ≤ 32 by decide).trans (gap j hj)) (.head _)
  have effect := (stacked (off := off) (k := 32) e (by omega) writes).mono
    (qs := [(s.regs 2 + 8, 56), (s.regs 2 + word off, 32)]) fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact ⟨_, .tail _ (.head _), 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 32 by decide⟩
  refine answer (n := 0) (t := ret s (s.regs 2 + word off) 25 32
    (LegacyBuffer.move s.mem (s.regs 2 + word off) (s.regs 10) 23)) ?_ free
    (kept_changes writes fun _ => slots (off := off) (k := 32) e (by omega))
    ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, fun i hi => LegacyBuffer.move_byte i hi, effect⟩
  unfold plan
  dsimp only
  rw [e.pc]
  iterate 15 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, buffer]

/-- moveSliceNoScan copies the buffer to the heap. -/
theorem copies (u : Usable p A) : MovesSlice p (library A) A.strict depth := by
  intro I start s off e _ source _ _ _ room
  have eq : plan A s = (32, ret s (A.top s.mem) 25 32
      (A.take s.mem 32 fun i => s.mem (s.regs 2 + word off + word i))) := by
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 16 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, source]
  obtain ⟨-, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 32)]) u room
      fun i => s.mem (s.regs 2 + word off + word i)
  exact answerTake eq room ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, ⟨read, write, fresh, live⟩, bytes, effect⟩

end BtcLean.Impl.ISA.RV64.Runtime
