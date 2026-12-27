import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.SizeWords
import BtcLean.Impl.ISA.X86.Chain.WitnessSigOps.Frame
import BtcLean.Impl.ISA.X86.Chain.WitnessSigOps.Site
import BtcLean.Script.SigOps.Witness

/-!
# The tests of Core's count for a witness program on x86-64

`WitnessSigOps` counts something only for programs of version 0. A program of 20
bytes counts 1. For a program of 32 bytes the last item of the witness is a
script.

Checked claims:

* `itemStart`: the function returns the count in all other cases. Otherwise it
  has the range of the last item.
* `itemEnd`: the end of the function gives the count to the caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt Since add_sub_cancel_word changes_copy changes_frozen
  changes_parts ends_apart taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r u : Nat → Word}
  {f g : Flags} {b : Word} {program item : List UInt8} {witness : List (List UInt8)}
  {v c n cost : Nat} {m heap : Memory}

/-- What the function returns: the low half of the count `n`. -/
def ItemBack (H : Heap (UserData p)) (r : Nat → Word) (f : Flags) (fs : Word) (n cost : Nat)
    (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64WitnessSigOpsBase, r, f, m, fs⟩ [(r 4 - 4200#64, 4200)] fun q heap =>
    Since H [] [(r 4 - 4200#64, 4200)] cost m heap ∧ q 0 = BitVec.ofNat 64 (n % 2 ^ 32)

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem itemEnd (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4200#64, 4200)) (top : Shown (reads p) 8 (r 4, 8))
    (frame : ItemFrame p fs r m heap) (since : Since H [] [(r 4 - 4200#64, 4200)] cost m heap)
    (u4 : u 4 = r 4 - 88#64) (df : Forward u) (kept : Keeps [13, 14, 15] u r)
    (u0 : u 0 = BitVec.ofNat 64 (n % 2 ^ 32)) :
    Leads p lib ⟨coreAMD64WitnessSigOpsBase + 250#64, u, g, heap, fs⟩
      (ItemBack H r f fs n cost m) := by
  obtain ⟨code, callees, back, s12, s5, s3, sg⟩ := frame
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .witnessSigOps
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) since.keeps
    ⟨since, by x_fact⟩

/-- The function has the last item of the witness. -/
def ItemFound (p : Permissions) (fs : Word) (r : Nat → Word) (item : List UInt8) (m : Memory) :
    State → Prop :=
  Reached (coreAMD64WitnessSigOpsBase + 80#64) fs fun u heap => u 4 = r 4 - 88#64 ∧ Forward u ∧
    u 12 = u 3 + BitVec.ofNat 64 item.length ∧ Keeps [13, 14, 15] u r ∧ ItemFrame p fs r m heap ∧
    Changes [(r 4 - 4200#64, 4200)] m heap ∧ BytesAt (user p) (u 3) item heap

set_option maxRecDepth 65536 in
/-- The tests of the version and of the size. -/
theorem itemStart (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (callees : Linked p CoreBlockAMD64.image m) (site : ItemSite p H r v program b c witness m) :
    Leads p lib ⟨coreAMD64WitnessSigOpsBase, r, f, m, fs⟩ fun t =>
      ItemBack H r f fs (witnessSigOps v program witness) 0 m t ∨ ∃ item,
        witness.getLast? = some item ∧
          witnessSigOps v program witness = sigOpCount true item ∧
            ItemFound p fs r item m t := by
  obtain ⟨link, df, stack, top, taken, version, few, object, vector, off, items, small, room⟩ :=
    site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have first := vector.first
  have last := vector.last
  have fit := vector.fit
  have large : largeLimit < 2 ^ 63 := by decide
  have limit := vector.small
  have code' := code .witnessSigOps
  x_run code' 248 250 280 80
  refine leads_pause (known := fun mid => Changes [(r 4 - 88#64, 88)] m mid ∧
    ItemFrame p fs r m mid) ⟨by region, ?_⟩ ?_
  · constructor <;> x_fact
  rintro mid ⟨stores, frame⟩
  have part : Part (r 4 - 88#64, 88) (r 4 - 4200#64, 4200) := by region
  have more : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have old := changes_parts (qs := [(r 4 - 4200#64, 4200)]) stores (by simpa using part)
  have still := changes_frozen (p := user p) old (by simpa using stack.write)
  have copy := changes_copy old (a := r 6) (n := 24) (by simpa using off.mono more)
  have first : readLE mid (r 6) 8 = b := by x_fact
  have last : readLE mid (r 6 + 8#64) 8 = b + BitVec.ofNat 64 program.length := by x_fact
  obtain ⟨header, start, begin_, end_, below, rows⟩ := items.frozen still
  obtain ⟨headerAt, headerFixed⟩ := header.user
  have since : Since H [] [(r 4 - 4200#64, 4200)] 0 m mid :=
    Since.changes old (by simpa using taken_part taken more)
  have back {q : Nat → Word} {g : Flags} {n : Nat} (q4 : q 4 = r 4 - 88#64) (df : Forward q)
      (q0 : q 0 = BitVec.ofNat 64 (n % 2 ^ 32)) (kept : Keeps [13, 14, 15] q r)
      (eq : witnessSigOps v program witness = n) :
      Leads p lib ⟨coreAMD64WitnessSigOpsBase + 250#64, q, g, mid, fs⟩ fun t =>
        ItemBack H r f fs (witnessSigOps v program witness) 0 m t ∨ ∃ item,
          witness.getLast? = some item ∧
            witnessSigOps v program witness = sigOpCount true item ∧
              ItemFound p fs r item m t :=
    .mono (itemEnd host link stack top frame since q4 df kept (by rw [q0, eq])) fun _ => .inl
  clear stores copy vector
  replace old := fun _ : Unit => old
  have code' := frame.code .witnessSigOps
  rw [version]
  by_cases zero : v = 0
  swap
  · refine leads_branch (fun yes => absurd ((same_word (k := 0) (by omega) (by decide)).mp yes)
      zero) fun _ => ?_
    x_run code' 250
    exact back (n := 0) (by x_fact) (by x_fact) (by x_fact; rfl) (by x_keeps)
      (witnessSigOps_of_version_ne_zero zero _ _)
  subst zero
  refine leads_branch (fun _ => ?_) fun no => absurd rfl no
  x_run code' 250 280 80
  rw [add_sub_cancel_word]
  have limit' : program.length < 2 ^ 64 := by omega
  by_cases hash : program.length = 20
  · refine leads_branch (fun _ => ?_) fun no => absurd (by rw [hash]) no
    x_run code' 250
    exact back (n := 1) (by x_fact) (by x_fact) (by x_fact; rfl) (by x_keeps)
      (by simp [witnessSigOps, hash])
  refine leads_branch (fun yes => absurd ((ofNat_same limit' (by decide)).mp yes) hash) fun _ => ?_
  x_run code' 250 280 80
  by_cases script : program.length = 32
  swap
  · refine leads_branch (fun yes => absurd ((ofNat_same limit' (by decide)).mp yes) script)
      fun _ => ?_
    exact back (n := 0) (by x_fact) (by x_fact) (by x_fact; rfl) (by x_keeps)
      (by simp [witnessSigOps, hash, script])
  refine leads_branch (fun _ => ?_) fun no => absurd (by rw [script]) no
  rcases List.eq_nil_or_concat witness with empty | ⟨front, item, shape⟩
  · subst empty
    replace end_ : readLE mid (r 2 + 8#64) 8 = start := by simpa using end_
    x_run code' 80 250
    exact back (n := 0) (by x_fact) (by x_fact) (by x_fact; rfl) (by x_keeps)
      (by simp [witnessSigOps, script])
  subst shape
  have row := rows.at (i := front.length) (by simp)
  simp only [List.concat_eq_append, List.getElem_concat_length, List.length_append,
    List.length_singleton] at row end_ below
  obtain ⟨x, place⟩ : ∃ x, start + BitVec.ofNat 64 (24 * front.length) = x := ⟨_, rfl⟩
  rw [place] at row
  replace end_ : readLE mid (r 2 + 8#64) 8 = x + 24#64 := by
    rw [end_, ← place, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  obtain ⟨object, s, one, two, text⟩ := row
  obtain ⟨objectAt, objectFixed⟩ := object.user
  have apart : ¬x + 24#64 = start := by
    have := ends_apart (b := start) (n := 24 * front.length + 24) (by omega) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, place] at this
  x_run code' 80 250
  rw [ite_eq_right apart]
  x_run code' 80 250
  refine .done (.inr ⟨item, by simp, by simp [witnessSigOps, script], rfl, rfl, by x_fact,
    by x_fact, by x_fact, by dsimp only; x_keeps, frame, old (), ?_⟩)
  dsimp only
  simp only [↓readPut]
  exact text

end BtcLean.Impl.ISA.X86.Chain
