import BtcLean.Impl.ISA.RV64.Chain.HeldVector
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.WitnessProgram.Words
import BtcLean.Impl.ISA.RV64.Chain.WitnessSigOps.Saved
import BtcLean.Impl.ISA.RV64.Chain.WitnessSigOps.Site
import BtcLean.Script.SigOps.Witness

/-!
# The tests of Core's count for a witness program

`WitnessSigOps` counts something only for programs of version 0. A program of 20
bytes counts 1. For a program of 32 bytes the last item of the witness is a
script.

Checked claims:

* `itemStart`: the function returns the count in all other cases. Otherwise it
  has the range of the last item.
* `itemEnd`: the end of the function gives the count to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell b d : Word} {program item : List UInt8} {witness : List (List UInt8)} {v c n cost : Nat}
  {m mid heap : Memory}

/-- What the function returns: the low half of the count `n`. -/
def ItemBack (H : Heap (Data p)) (r : Nat → Word) (n cost : Nat) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64WitnessSigOpsBase, r, m⟩ [(r 2 - 4208#64, 4208)] fun q heap =>
    Since H [] [(r 2 - 4208#64, 4208)] cost m heap ∧ q 10 = BitVec.ofNat 64 (n % 2 ^ 32)

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem itemEnd (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208))
    (saved : ItemSaved p lib cell r heap)
    (since : Since H [] [(r 2 - 4208#64, 4208)] cost m heap) (u2 : u 2 = r 2 - 112#64)
    (u8 : u 8 = cell) (u9 : u 9 = BitVec.ofNat 64 (n % 2 ^ 32))
    (kept : Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r) :
    Leads p lib ⟨coreRV64WitnessSigOpsBase + 186#64, u, heap⟩ (ItemBack H r n cost m) := by
  have code' := saved.code .witnessSigOps
  obtain ⟨host, _, _, s1, s8, s9, s18, s19, s20, s21, sg⟩ := id saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  rv_run code'
  rv_run code'
  refine handed_back link rfl ?_ ?_ since.keeps ⟨since, ?_⟩
  · rv_fact
  · rv_keeps
  · rv_fact

/-- The function has the last item of the witness. -/
def ItemFound (p : Permissions) (lib : Library) (cell : Word)
    (r : Nat → Word) (item : List UInt8) (m : Memory) : State → Prop :=
  Reached (coreRV64WitnessSigOpsBase + 72#64) fun u heap => u 2 = r 2 - 112#64 ∧ u 8 = cell ∧
    u 20 = u 9 + BitVec.ofNat 64 item.length ∧ u 21 = 28#64 ∧
    Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r ∧ ItemSaved p lib cell r heap ∧
    Changes [(r 2 - 4208#64, 4208)] m heap ∧ BytesAt p (u 9) item heap

set_option maxRecDepth 65536 in
/-- The tests of the version and of the size. -/
theorem itemStart (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (callees : Linked p CoreBlockRV64.image m) (site : ItemSite p H r v program b c witness m) :
    Leads p lib ⟨coreRV64WitnessSigOpsBase, r, m⟩ fun t =>
      ItemBack H r (witnessSigOps v program witness) 0 m t ∨ ∃ item,
        witness.getLast? = some item ∧
          witnessSigOps v program witness = sigOpCount true item ∧
            ItemFound p lib cell r item m t := by
  obtain ⟨link, stack, taken, version, few, object, vector, off, items, small, room⟩ := site
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have first := vector.first
  have last := vector.last
  have fit := vector.fit
  have large : largeLimit < 2 ^ 63 := by decide
  have limit := vector.small
  have code' := code .witnessSigOps
  rv_run code' 184 186 216 72
  refine leads_pause (known := fun mid => Changes [(r 2 - 112#64, 112)] m mid ∧
    ItemSaved p lib cell r mid) ⟨by region, ?_⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨stores, saved⟩
  have part : Part (r 2 - 112#64, 112) (r 2 - 4208#64, 4208) := by region
  have old := changes_parts (qs := [(r 2 - 4208#64, 4208)]) stores (by simpa using part)
  have still := changes_frozen (p := p) old (by simpa using stack.write)
  have copy := changes_copy old (a := r 11) (n := 24) (by simpa using off)
  have first : readLE mid (r 11) 8 = b := by rv_fact
  have last : readLE mid (r 11 + 8#64) 8 = b + BitVec.ofNat 64 program.length := by rv_fact
  obtain ⟨header, start, begin_, end_, below, rows⟩ := items.frozen still
  have headerAt := header.shown
  have since : Since H [] [(r 2 - 4208#64, 4208)] 0 m mid :=
    Since.changes old (by simpa using taken)
  have back {q : Nat → Word} {n : Nat} (q2 : q 2 = r 2 - 112#64) (q8 : q 8 = cell)
      (q9 : q 9 = BitVec.ofNat 64 (n % 2 ^ 32)) (kept : Keeps [3, 4, 22, 23, 24, 25, 26, 27] q r)
      (eq : witnessSigOps v program witness = n) :
      Leads p lib ⟨coreRV64WitnessSigOpsBase + 186#64, q, mid⟩ fun t =>
        ItemBack H r (witnessSigOps v program witness) 0 m t ∨ ∃ item,
          witness.getLast? = some item ∧
            witnessSigOps v program witness = sigOpCount true item ∧
              ItemFound p lib cell r item m t :=
    .mono (itemEnd link stack saved since q2 q8 (by rw [q9, eq]) kept) fun _ => .inl
  clear stores copy vector
  replace old := fun _ : Unit => old
  have code' := saved.code .witnessSigOps
  by_cases zero : v = 0
  swap
  · refine leads_branch (fun yes => absurd (ofNat_zero (by omega) yes) zero) fun _ => ?_
    rv_run code' 186
    exact back (n := 0) (by rv_fact) (by rv_fact) (by rv_fact; rfl) (by rv_keeps)
      (witnessSigOps_of_version_ne_zero zero _ _)
  subst zero
  refine leads_branch (fun _ => ?_) fun no => absurd rfl no
  rv_run code' 184 186 216 72
  rw [add_sub_cancel_word]
  have limit' : program.length < 2 ^ 64 := by omega
  by_cases hash : program.length = 20
  · refine leads_branch (fun _ => ?_) fun no => absurd (by rw [hash]) no
    rv_run code' 184 186 216 72
    exact back (n := 1) (by rv_fact) (by rv_fact) (by rv_fact; rfl) (by rv_keeps)
      (by simp [witnessSigOps, hash])
  refine leads_branch (fun yes => absurd (ofNat_same limit' (by decide) yes) hash) fun _ => ?_
  rv_run code' 184 186 216 72
  by_cases script : program.length = 32
  swap
  · refine leads_branch (fun yes => absurd (ofNat_same limit' (by decide) yes) script) fun _ => ?_
    exact back (n := 0) (by rv_fact) (by rv_fact) (by rv_fact; rfl) (by rv_keeps)
      (by simp [witnessSigOps, hash, script])
  refine leads_branch (fun _ => ?_) fun no => absurd (by rw [script]) no
  rcases List.eq_nil_or_concat witness with empty | ⟨front, item, shape⟩
  · subst empty
    replace end_ : readLE mid (r 12 + 8#64) 8 = start := by simpa using end_
    rv_run code' 72 186
    exact back (n := 0) (by rv_fact) (by rv_fact) (by rv_fact; rfl) (by rv_keeps)
      (by simp [witnessSigOps, script])
  subst shape
  have row := rows.at (i := front.length) (by simp)
  simp only [List.concat_eq_append, List.getElem_concat_length, List.length_append,
    List.length_singleton] at row end_ below
  obtain ⟨x, place⟩ : ∃ x, start + BitVec.ofNat 64 (24 * front.length) = x := ⟨_, rfl⟩
  rw [place] at row
  replace end_ : readLE mid (r 12 + 8#64) 8 = x + 24#64 := by
    rw [end_, ← place, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  obtain ⟨object, s, one, two, text⟩ := row
  have objectAt := object.shown
  have apart : ¬x + 24#64 = start := by
    have := ends_apart (b := start) (n := 24 * front.length + 24) (by omega) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, place] at this
  rv_run code' 72 186
  rw [ite_eq_right apart]
  rv_run code' 72 186
  refine .done (.inr ⟨item, by simp, by simp [witnessSigOps, script], rfl, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved, old (), ?_⟩)
  dsimp only
  simp only [↓readPut]
  exact text

end BtcLean.Impl.ISA.RV64.Chain
