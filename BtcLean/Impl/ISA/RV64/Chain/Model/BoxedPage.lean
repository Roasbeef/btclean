import BtcLean.Impl.ISA.RV64.Chain.Model.BoxedCall
import BtcLean.Impl.ISA.RV64.Chain.Model.Prepared

/-!
  # A caller with a btcutil.Block that has filled a page

  The caller has written the objects of the function to the page at 0x0f800000. Some parts of the
  page become inputs, and the function may write the others.

  Checked claims:
  * `BoxedCall.paged`: the function can start with any page.
  * `far_owned`, `far_off`: the program may read and write the page, and it is not on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

variable {serve : Word → State → State} {S : Given} {u : Nat → Word} {bs : List Word}
  {b : BtcLean.Block} {a lim : Word} {more bytes : List (BitVec 8)}
  {limit e spill depth cost al k n : Nat}

/-- The program may read and write the page. -/
theorem far_owned (step : k % al = 0) (fit : 8 % al = 0) (le : k + n ≤ 0x1000) :
    Owned access.readable access.writable al (BitVec.ofNat 64 (0x0f800000 + k), n) := by
  have at_ : (BitVec.ofNat 64 (0x0f800000 + k)).toNat = 0x0f800000 + k := by
    rw [BitVec.toNat_ofNat]
    omega
  have even : (0x0f800000 + k) % al = 0 := by
    have : al ∣ 0x0f800000 := (Nat.dvd_of_mod_eq_zero fit).trans (by decide)
    exact Nat.mod_eq_zero_of_dvd (this.add (Nat.dvd_of_mod_eq_zero step))
  refine ⟨⟨by dsimp only; rwa [at_], by dsimp only; omega, fun _ _ => trivial⟩, by
    dsimp only; omega, fun j lt => ?_⟩
  change 0x0f001000 ≤ (BitVec.ofNat 64 (0x0f800000 + k) + BitVec.ofNat 64 j).toNat
  dsimp only at lt
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

/-- The page is not on the stack. -/
theorem far_off (le : n ≤ 0x1000) {s : Word × Nat} (sub : Covered [s] [(0x0f800000#64, n)]) :
    Off (program serve) s := fun x hit => .inl (by
  obtain ⟨q, mem, part⟩ := sub s (.head _)
  obtain rfl := List.mem_singleton.mp mem
  have hit : (x - 0x0f800000#64).toNat < n := part x hit
  change x.toNat < 0x20000000
  bv_omega)

/-- The function can start with any page. The parts `K` of the page are inputs. -/
theorem BoxedCall.paged
    (call : BoxedCall S u bs b a lim limit e more spill depth cost (program serve))
    (size : bytes.length = n) (le : n ≤ 0x1000) :
    ∃ m' : Memory, Holds ⟨fun _ => True, m'⟩ 0x0f800000 bytes ∧
      (∀ x, ¬(program serve).p.writable x → m' x = S.start x) ∧
      (∀ x, Outside [(0x0f800000#64, n)] x → m' x = S.start x) ∧
      ∀ K rs l : List (Word × Nat), Covered K [(0x0f800000#64, n)] →
        Covered rs ([(u 2 + 8#64, spill), (0x0f800000#64, n)] ++ boxCells bs) →
        Covered l ([(u 2 + 8#64, spill), (0x0f800000#64, n)] ++ boxCells bs) → Separate rs l →
        (∀ s ∈ rs, Away s K) →
        Ready (program serve) (S.keep m' K) u m' rs l ((program serve).deep + depth) cost ∧
          Extends S (S.keep m' K) ∧
          ∀ s, Covered [s] ([(u 2 + 8#64, spill), (0x0f800000#64, n)] ++ boxCells bs) →
            Away s K → Able (program serve) (S.keep m' K) s := by
  have ready := call.page n le
  have writes : Changes [(0x0f800000#64, n)] S.start fun x =>
      if (x - 0x0f800000#64).toNat < n then bytes.getD (x - 0x0f800000#64).toNat 0
      else S.start x :=
    fun x off => ite_eq_right (outside_iff.mp off _ (.head _))
  refine ⟨fun x => if (x - 0x0f800000#64).toNat < n then
    bytes.getD (x - 0x0f800000#64).toNat 0 else S.start x,
    ⟨by omega, fun j lt => ⟨trivial, ?_⟩⟩, ?_, writes, ?_⟩
  · have here : (BitVec.ofNat 64 (0x0f800000 + j) - 0x0f800000#64).toNat = j := by bv_omega
    dsimp only
    rw [here, ite_eq_left (by omega), List.getD_eq_getElem]
  · exact fun x fixed => writes x (outside_iff.mpr fun s mem hit =>
      fixed (ready.able s (.tail _ (List.mem_append_left _ mem)) x hit).1)
  · intro K rs l inner sub use apart away
    have more : Changes ([(u 2 + 8#64, spill), (0x0f800000#64, n)] ++ boxCells bs) S.start _ :=
      fun x off => writes x (outside_iff.mpr fun s mem => outside_iff.mp off s
        (.tail _ (List.mem_append_left _ mem)))
    have inner' : Covered K ([(u 2 + 8#64, spill), (0x0f800000#64, n)] ++ boxCells bs) :=
      fun s mem => by
        obtain ⟨q, one, part⟩ := inner s mem
        exact ⟨q, .tail _ (List.mem_append_left _ one), part⟩
    obtain ⟨start, ext⟩ := ready.prepared (K := K) more sub (by rwa [List.append_nil]) apart inner'
      (fun s mem => far_off le fun q one => by
        obtain rfl := List.mem_singleton.mp one
        exact inner q mem) away
    refine ⟨start, ext, fun s one far => ?_⟩
    obtain ⟨q, mem, part⟩ := one s (.head _)
    exact ((ready.able q mem).part part).keep far

end BtcLean.Impl.ISA.RV64.Chain.Model
