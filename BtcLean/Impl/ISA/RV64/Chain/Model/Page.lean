import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsCall
import BtcLean.Impl.ISA.RV64.Chain.Model.Prepared
import Mathlib.Data.List.GetD

/-!
  # A caller that has filled a page

  The function has no inputs from the images. Its caller has written the objects of the
  function to the page at 0x0f001000. Some parts of the page become inputs, and the function
  may write the others.

  Checked claims:
  * `Called.page`: the function can start with any page.
  * `page_owned`: the program may read and write the page.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

variable {serve : Word → State → State} {S : Given} {u : Nat → Word} {m : Memory}
  {spill depth calls al k n : Nat} {bytes : List (BitVec 8)}

/-- The program may read and write the page. -/
theorem page_owned (step : k % al = 0) (fit : 8 % al = 0) (le : k + n ≤ 0x1000) :
    Owned access.readable access.writable al (BitVec.ofNat 64 (0x0f001000 + k), n) := by
  have at_ : (BitVec.ofNat 64 (0x0f001000 + k)).toNat = 0x0f001000 + k := by
    rw [BitVec.toNat_ofNat]
    omega
  have even : (0x0f001000 + k) % al = 0 := by
    have : al ∣ 0x0f001000 := (Nat.dvd_of_mod_eq_zero fit).trans (by decide)
    exact Nat.mod_eq_zero_of_dvd (this.add (Nat.dvd_of_mod_eq_zero step))
  refine ⟨⟨by dsimp only; rwa [at_], by dsimp only; omega, fun _ _ => trivial⟩, by
    dsimp only; omega, fun j lt => ?_⟩
  change 0x0f001000 ≤ (BitVec.ofNat 64 (0x0f001000 + k) + BitVec.ofNat 64 j).toNat
  dsimp only at lt
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

/-- The page is not on the stack. -/
theorem page_off (le : n ≤ 0x1000) {s : Word × Nat} (sub : Covered [s] [(0x0f001000#64, n)]) :
    Off (program serve) s := fun x hit => .inl (by
  obtain ⟨q, mem, part⟩ := sub s (.head _)
  obtain rfl := List.mem_singleton.mp mem
  have hit : (x - 0x0f001000#64).toNat < n := part x hit
  change x.toNat < 0x20000000
  bv_omega)

/-- The function can start with any page. The parts `K` of the page are inputs. -/
theorem Called.page (call : Called S u m [] spill depth calls (program serve))
    (size : bytes.length = n) (le : n ≤ 0x1000) :
    ∃ m' : Memory, Holds ⟨fun _ => True, m'⟩ 0x0f001000 bytes ∧
      (∀ x, ¬(program serve).p.writable x → m' x = m x) ∧
      ∀ K rs l : List (Word × Nat), Covered K [(0x0f001000#64, n)] →
        Covered rs [(u 2 + 8#64, spill), (0x0f001000#64, n)] →
        Covered l [(u 2 + 8#64, spill), (0x0f001000#64, n)] → Separate rs l →
        (∀ s ∈ rs, Away s K) →
        Ready (program serve) (S.keep m' K) u m' rs l ((program serve).deep + depth)
          (calls * (program serve).fee) ∧ Extends S (S.keep m' K) ∧
        ∀ s, Covered [s] [(0x0f001000#64, n)] → Away s K →
          Able (program serve) (S.keep m' K) s := by
  have ready := call.behind n le
  rw [show BitVec.ofNat 64 (0x0f001000 + ([] : List (BitVec 8)).length) = 0x0f001000#64 from rfl]
    at ready
  refine ⟨fun x => if (x - 0x0f001000#64).toNat < n then
    bytes.getD (x - 0x0f001000#64).toNat 0 else m x, ⟨by omega, fun j lt => ⟨trivial, ?_⟩⟩, ?_, ?_⟩
  · have here : (BitVec.ofNat 64 (0x0f001000 + j) - 0x0f001000#64).toNat = j := by bv_omega
    dsimp only
    rw [here, ite_eq_left (by omega), List.getD_eq_getElem]
  all_goals
    have writes : Changes [(u 2 + 8#64, spill), (0x0f001000#64, n)] m fun x =>
        if (x - 0x0f001000#64).toNat < n then bytes.getD (x - 0x0f001000#64).toNat 0 else m x :=
      fun x off => ite_eq_right (outside_iff.mp off _ (.tail _ (.head _)))
  · exact fun x fixed =>
      writes x (outside_iff.mpr fun s mem hit => fixed (ready.able s mem x hit).1)
  · intro K rs l inner sub use apart away
    obtain ⟨start, e⟩ := ready.prepared (K := K) writes sub (by rwa [List.append_nil]) apart
      (fun s mem => by
        obtain ⟨q, one, part⟩ := inner s mem
        exact ⟨q, List.mem_append_left _ (.tail _ one), part⟩)
      (fun s mem => page_off le fun q one => by
        obtain rfl := List.mem_singleton.mp one
        exact inner q mem) away
    refine ⟨start, e, fun s one far => ?_⟩
    obtain ⟨q, mem, part⟩ := one s (.head _)
    obtain rfl := List.mem_singleton.mp mem
    exact ((ready.able _ (.tail _ (.head _))).part part).keep far

end BtcLean.Impl.ISA.RV64.Chain.Model
