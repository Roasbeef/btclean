import BtcLean.Impl.ISA.X86.Chain.Model.Library
import BtcLean.Impl.ISA.X86.Chain.ThresholdState

/-!
  # A simple `thresholdState`

  The function returns the state of one soft fork for one chain and keeps the map.

  Checked claims:
  * `thresholdState_serves`: such a function meets the assumption about `thresholdState`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Fresh IndexView StateView)
open BtcLean.Impl.ISA.RV64.Chain (StatesAt)
open BtcLean.Impl.ISA.RV64.Chain.Model (Grows)
open BtcLean.Consensus BlockRules Go Wide

/-- Return the state number `n` without an error. -/
def stateAnswer (n : Nat) (s : State) : State :=
  back s (fun k => if k = 0 then BitVec.ofNat 64 n else if k = 3 then 0#64 else s.regs k) s.mem

variable {serve : Word → State → State} {V : IndexView} {W : StateView}
  {T : Hash256 → List BlockHeader} {f : List (BitVec 8) → Word} {n : Nat} {F : SoftFork}
  {i p : Word} {period threshold : Nat} {l : List BlockHeader}

/-- A function with this answer meets the assumption, for a map of which only the ranges
matter. -/
theorem thresholdState_serves
    (same : ∀ {m m' p ms c}, W.holds m p ms c → (∀ s ∈ ms, Symbolic.Same s m m') →
      W.holds m' p ms c)
    (at_ : serve 0x7b9300#64 = stateAnswer (stateCode (F.state period threshold l))) :
    ThresholdState (program serve) V W T f n F i p period threshold l where
  same := same
  state S r g m fs d b old c cost call states ready _ able _ _ := by
    have out : ∀ s ∈ old, Fresh (program serve).base m m old s := fun s mem x hit =>
      ⟨(able s mem x hit).1, (able s mem x hit).2.1,
        (ready.shown s (List.mem_append_right _ mem) x hit).live, fun _ => ⟨s, mem, hit⟩⟩
    refine (leads_back at_ rfl ready (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (result := fun q heap => q 0 = BitVec.ofNat 64 (stateCode (F.state period threshold l)) ∧
        q 3 = 0#64 ∧ BtcLean.Impl.Btcd.RiscV.readLE heap (i + 40#64) 4 = 0#64 ∧
        ∃ ms c', StatesAt (program serve).base W T F period threshold heap p ms c' ∧
          c'.keys.card ≤ c.keys.card + l.length / period ∧
          ∀ s ∈ ms, Fresh (program serve).base m heap old s)
      ⟨rfl, rfl, call.free, old, c, states, Nat.le_add_right _ _, out⟩).mono fun _ back =>
      { back with
        kept := fun x safe off => back.kept x safe (outside_iff.mpr fun q one =>
          outside_iff.mp off q (List.mem_append_left _ one)) }

end BtcLean.Impl.ISA.X86.Chain.Model
