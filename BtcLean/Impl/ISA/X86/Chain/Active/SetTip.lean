import BtcLean.Impl.ISA.RV64.Chain.Active.SetTip
import BtcLean.Impl.ISA.X86.Chain.Active.ChainGrow
import BtcLean.Impl.ISA.X86.Chain.Tips.ChainCode

/-!
  # A new tip of the active chain in Core on x86-64

  Checked claims:
  * `leads_setTip`: `CChain::SetTip` makes the active chain the path from the genesis block to the
    given entry. The old chain may be longer or shorter, and it may be another branch.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt EntryVector Since TipSet Unused below_below
  below_cons below_top changes_copy changes_frozen entries_between entries_eight fixed_copy
  grownSize height_form keeps_copy length_below offsets_ne part_slice path_at path_length path_meets
  taken_part tipSize)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs c a b : Word}
  {cap room k d n : Nat} {es old : Branch} {xs ys : List Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags}

/-- What the function may change apart from the old block. -/
abbrev setTipParts (c : Word) (r : Nat → Word) : List (Word × Nat) :=
  [(c, 24), (r 4 - 4248#64, 4248)]

/-- The code and the saved registers. -/
private def SetSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  Linked p CoreChainAMD64.image heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 5 ∧ readLE heap (r 4 - 16#64) 8 = r 3 ∧
    readLE heap (r 4 - 32#64) 8 = readLE heap (fs + 40#64) 8

/-- They survive a step that keeps the frame. -/
private theorem SetSaved.copied {mid : Memory} (saved : SetSaved p fs r m mid)
    (host : Host p lib fs) (same : Frozen (user p) mid heap)
    (frame : Copy mid heap (r 4 - 32#64) (r 4 - 32#64) 40) : SetSaved p fs r m heap := by
  obtain ⟨code, back, s5, s3, sg⟩ := saved
  have guard := fixed_copy (p := user p) same host.guardFixed
  exact ⟨code.frozen same, by x_fact, by x_fact, by x_fact, by x_fact⟩

/-- The registers of the function. -/
private def SetRegs (c : Word) (r u : Nat → Word) : Prop :=
  u 4 = r 4 - 40#64 ∧ u 5 = c ∧ Keeps [12, 13, 14, 15] u r ∧ Forward u

/-- What the caller provides. The branch of the old active chain is `old`. -/
private def SetSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs c a : Word)
    (cap : Nat) (es old : Branch) (r : Nat → Word) (m : Memory) : Prop :=
  Host p lib fs ∧ Canonical (readLE m (r 4) 8) ∧ Shown (reads p) 8 (r 4, 8) ∧
    Owned (reads p) (writes p) 16 (r 4 - 4248#64, 4248) ∧ BranchAt (user p) es m ∧
      BranchAt (user p) old m

/-- The goal of the function. -/
private abbrev SetDone (p : Permissions) (H : Heap (UserData p)) (fs c a : Word) (cap : Nat)
    (es : Branch) (d : Nat) (r : Nat → Word) (f : Flags) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64SetTipBase, r, f, m, fs⟩ ((a, 8 * cap) :: setTipParts c r) fun _ fin =>
    TipSet (user p) H c a cap es d (setTipParts c r) m fin

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem set_exit (site : SetSite p lib H fs c a cap es old r m)
    (saved : SetSaved p fs r m heap) (regs : SetRegs c r u)
    (set : TipSet (user p) H c a cap es d (setTipParts c r) m heap) :
    Leads p lib ⟨coreAMD64SetTipBase + 121#64, u, g, heap, fs⟩
      (SetDone p H fs c a cap es d r f m) := by
  obtain ⟨code, back, s5, s3, sg⟩ := saved
  obtain ⟨host, link, top, stack, _⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨u4, u5, kept, df⟩ := regs
  have code' := code .setTip
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact)
    set.choose_spec.choose_spec.2.2.keeps set

/-- The state of the loop. The row `ys` has the entries of the branch `es` above the height `k`, and
from this height down it has those of `xs`. -/
private def SetTurn (p : Permissions) (H : Heap (UserData p)) (fs c a : Word)
    (cap d : Nat) (es : Branch) (xs : List Word) (r : Nat → Word) (m : Memory) (b : Word)
    (room k : Nat) (ys : List Word) (heap : Memory) : Prop :=
  SetSaved p fs r m heap ∧ BranchAt (user p) es heap ∧ EntryVector (user p) H c b room ys heap ∧
    Apart (r 4 - 4248#64, 4256) (b, 8 * room) ∧
    (b = a ∧ room = cap ∨ Unused H m (b, 8 * room)) ∧
    Since H [(a, 8 * cap)] (setTipParts c r) d m heap ∧ ys.length = es.length ∧
    (∀ j, k < j → j < es.length → ys[j]? = some (es.below j).tip) ∧ ∀ i ≤ k, ys[i]? = xs[i]?

/-- An entry of a branch is not null. -/
private theorem tip_live (host : Host p lib fs) (branch : BranchAt (user p) es m)
    (some : es ≠ []) : es.tip ≠ 0#64 := by
  obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil some
  have links : Shown (reads p) 8 _ := branch.1.links.shown
  exact host.live (a := e.1) (by region)

/-- The lower part of a branch is not empty. -/
private theorem below_some (lt : k < es.length) : es.below k ≠ [] := fun none => by
  have := length_below lt
  rw [none] at this
  exact absurd this (by simp)

/-- If the row has the entry of the branch at the height `k`, the function is done. -/
private theorem set_done (site : SetSite p lib H fs c a cap es old r m)
    (start : xs = (old.path ++ List.replicate n 0#64).take es.length) (lt : k < es.length)
    (turn : SetTurn p H fs c a cap d es xs r m b room k ys heap) (regs : SetRegs c r u)
    (meet : ys[k]? = some (es.below k).tip) :
    Leads p lib ⟨coreAMD64SetTipBase + 121#64, u, g, heap, fs⟩
      (SetDone p H fs c a cap es d r f m) := by
  have ⟨host, _, _, _, one, two⟩ := id site
  obtain ⟨saved, branch, vector, off, place, since, size, above, low⟩ := turn
  rw [path_meets (tip_live host (one.below k) (below_some lt)) one two start size lt above low
    meet] at vector
  exact set_exit site saved regs ⟨b, room, vector, place, since⟩

set_option maxRecDepth 65536 in
/-- The comparison at the height `k`. -/
private theorem set_check (site : SetSite p lib H fs c a cap es old r m)
    (start : xs = (old.path ++ List.replicate n 0#64).take es.length) (lt : k < es.length)
    (turn : SetTurn p H fs c a cap d es xs r m b room k ys heap) (regs : SetRegs c r u)
    (u3 : u 3 = (es.below k).tip) (u2 : u 2 = b) (u0 : u 0 = BitVec.ofNat 64 k)
    (loop : ∀ (v : Nat → Word) (g : Flags), SetRegs c r v → v 3 = (es.below k).tip → v 2 = b →
      v 0 = b + BitVec.ofNat 64 (8 * k) → Leads p lib ⟨coreAMD64SetTipBase + 96#64, v, g, heap, fs⟩
        (SetDone p H fs c a cap es d r f m)) :
    Leads p lib ⟨coreAMD64SetTipBase + 112#64, u, g, heap, fs⟩
      (SetDone p H fs c a cap es d r f m) := by
  have ⟨saved, branch, vector, off, place, since, size, above, low⟩ := id turn
  have ⟨code, _⟩ := id saved
  have ⟨u4, u5, kept, df⟩ := id regs
  have here : Owned (reads p) (writes p) 8 _ :=
    vector.cell (i := k) (by have := vector.fit; omega)
  obtain ⟨v, at_⟩ : ∃ v, ys[k]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have item := vector.items k v at_
  rw [← entries_eight] at here item
  have code' := code .setTip
  x_run code' 96 121
  refine leads_branch (fun meet => ?_) fun other => ?_
  · exact set_done site start lt turn ⟨by x_fact, by x_fact, by x_keeps, by x_fact⟩
      (at_.trans (congrArg some meet))
  · exact loop _ _ ⟨by x_fact, by x_fact, by x_keeps, by x_fact⟩ (by x_fact) (by x_fact)
      (Eq.trans (by x_fact) (congrArg (b + ·) entries_eight))

set_option maxRecDepth 65536 in
/-- The loop from the store at the height `k` on. -/
private theorem set_loop (site : SetSite p lib H fs c a cap es old r m)
    (start : xs = (old.path ++ List.replicate n 0#64).take es.length) (lt : k < es.length)
    (turn : SetTurn p H fs c a cap d es xs r m b room k ys heap) (regs : SetRegs c r u)
    (u3 : u 3 = (es.below k).tip) (u2 : u 2 = b) (u0 : u 0 = b + BitVec.ofNat 64 (8 * k)) :
    Leads p lib ⟨coreAMD64SetTipBase + 96#64, u, g, heap, fs⟩
      (SetDone p H fs c a cap es d r f m) := by
  induction k using Nat.strong_induction_on generalizing u g ys heap with
  | _ k ih =>
  have ⟨host, link, top, stack, _, _⟩ := id site
  obtain ⟨saved, branch, vector, off, place, since, size, above, low⟩ := turn
  have ⟨code, _⟩ := id saved
  have ⟨u4, u5, kept, df⟩ := id regs
  have fit := vector.fit
  have small := vector.small
  unfold largeLimit at small
  have here : Owned (reads p) (writes p) 8 _ := vector.cell (i := k) (by omega)
  have inside : Part (b + BitVec.ofNat 64 (8 * k), 8) (b, 8 * room) := part_slice (by omega)
  have code' := code .setTip
  obtain ⟨t, tip⟩ : ∃ t, (es.below k).tip = t := ⟨_, rfl⟩
  rw [tip] at u3
  x_run code' 99
  refine leads_pause (known := fun e => Changes [(b + BitVec.ofNat 64 (8 * k), 8)] heap e ∧
    readLE e (b + BitVec.ofNat 64 (8 * k)) 8 = t ∧ BranchAt (user p) es e)
    ⟨by region, by x_fact; simp, by assumption⟩ ?_
  clear code code'
  rintro mid ⟨stores, value, still⟩
  replace branch := still
  have same : Frozen (user p) heap mid :=
    changes_frozen (p := user p) stores (List.forall_mem_singleton.mpr here.write)
  obtain ⟨vector, step⟩ := vector.set (by omega) stores value
  replace saved := saved.copied host same (changes_copy stores (List.forall_mem_singleton.mpr
    ((off.symm.mono inside).mono_right (by region))))
  replace since := since.again step (List.forall_mem_singleton.mpr (by
    rcases place with ⟨rfl, rfl⟩ | new
    · exact .inl ⟨_, .head _, .refl⟩
    · exact .inr new))
  rw [Nat.add_zero] at since
  have size' : (ys.set k t).length = es.length := by rw [List.length_set, size]
  have above' (j : Nat) (le : k ≤ j) (lt' : j < es.length) :
      (ys.set k t)[j]? = some (es.below j).tip := by
    rw [List.getElem?_set]
    split_ifs with is out
    · rw [← is, tip]
    · omega
    · exact above j (by omega) lt'
  have low' (i : Nat) (less : i < k) : (ys.set k t)[i]? = xs[i]? := by
    rw [List.getElem?_set_ne (by omega), low i (by omega)]
  have length := length_below lt
  have part := branch.below k
  obtain ⟨e, rest, cut⟩ := List.exists_cons_of_length_eq_add_one length
  rw [cut] at part length tip
  have links : Shown (reads p) 8 _ := part.1.links.shown
  have previous := part.1.previous
  rw [Branch.tip] at tip
  subst tip
  have ⟨code, _⟩ := id saved
  have code' := code .setTip
  x_run code' 121 108
  cases k with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj length)
    rw [Branch.tip, ite_eq_left rfl]
    have done : ys.set 0 e.1 = es.path := List.ext_getElem? fun j => by
      by_cases more : j < es.length
      · rw [above' j (Nat.zero_le j) more, path_at more]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [path_length]; omega)]
    rw [done] at vector
    exact set_exit site saved ⟨by x_fact, by x_fact, by x_keeps, by x_fact⟩
      ⟨b, room, vector, place, since⟩
  | succ k =>
    have lower : es.below k = rest := by
      rw [← below_below (Nat.le_succ k) lt, cut, below_cons (by simp at length; omega)]
      have top := below_top (es := rest)
      rwa [Nat.succ.inj length, Nat.add_sub_cancel] at top
    have lt' := Nat.lt_of_succ_lt lt
    have live := tip_live host (branch.below k) (below_some lt')
    rw [lower] at live
    rw [ite_eq_right live]
    have height := (branch.below k)
    rw [lower] at height
    obtain ⟨f, more, rfl⟩ := List.exists_cons_of_length_eq_add_one (Nat.succ.inj length)
    have links' : Shown (reads p) 8 _ := height.1.links.shown
    replace height := height.1.height
    rw [show more.length = k by simpa using length] at height
    have form := height_form (n := k) (by omega)
    rw [Branch.tip]
    have code' := saved.1 .setTip
    x_run code' 112
    rw [form.1]
    have turn' : SetTurn p H fs c a cap d es xs r m b room k (ys.set (k + 1) e.1) mid :=
      ⟨saved, branch, vector, off, place, since, size', fun j more lt => above' j more lt,
        fun i le => low' i (by omega)⟩
    exact set_check site start lt' turn' ⟨by x_fact, by x_fact, by x_keeps, by x_fact⟩
      (by rw [lower, Branch.tip]; x_fact) (by x_fact) (by x_fact) fun v g regs v3 v2 v0 =>
        ih k (Nat.lt_succ_self k) lt' turn' regs v3 v2 v0

set_option maxRecDepth 65536 in
/-- `SetTip` makes the active chain at RDI the path to the entry at RSI. Here `old` is the branch of
the old active chain. -/
theorem leads_setTip (host : Host p lib fs) (code : Linked p CoreChainAMD64.image m)
    (code2 : Linked p CoreActiveAMD64.image m) (cover : lib.Covers (heapLibrary (native H)))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4248#64, 4248)) (top : Shown (reads p) 8 (r 4, 8))
    (stackTaken : H.Owned m (r 4 - 4248#64) 4256)
    (vector : EntryVector (user p) H c a cap old.path m)
    (offObject : Apart (r 4 - 4248#64, 4256) (c, 24))
    (offBlock : Apart (r 4 - 4248#64, 4256) (a, 8 * cap)) (one : BranchAt (user p) es m)
    (two : BranchAt (user p) old m) (real : es ≠ []) (small : tipSize es old ≤ largeLimit)
    (room : ∃ k, H.room m (k + units (tipSize es old))) (r7 : r 7 = c) (r6 : r 6 = es.tip) :
    Leads p lib ⟨coreAMD64SetTipBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64SetTipBase, r, f, m, fs⟩ ((a, 8 * cap) :: setTipParts c r) fun _ fin =>
        TipSet (user p) H c a cap es (units (tipSize es old)) (setTipParts c r) m fin) := by
  have site : SetSite p lib H fs c a cap es old r m := ⟨host, link, top, stack, one, two⟩
  obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil real
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨_, taken, first, last, edge, fit, limit, own, live, gap, items⟩ := vector
  have object : Owned (reads p) (writes p) 8 (c, 24) := vector.object
  have bound := small
  unfold tipSize grownSize at bound
  rw [path_length] at bound last
  unfold largeLimit at bound
  rw [List.length_cons] at bound
  have links : Shown (reads p) 8 _ := one.1.links.shown
  rw [Branch.tip] at r6
  have code' := code .setTip
  have start := one
  clear one two
  x_run code' 40
  refine leads_pause (known := fun h => Changes [(r 4 - 40#64, 40)] m h ∧
    SetSaved p fs r m h ∧ Linked p CoreActiveAMD64.image h ∧ BranchAt (user p) (e :: rest) h)
    ⟨by region, ⟨by assumption, by x_fact, by x_fact, by x_fact, by x_fact⟩, by assumption,
      by assumption⟩ ?_
  clear code code' code2 start
  rintro mid ⟨stores, saved, code2, branch⟩
  have wide : Part (r 4 - 4248#64, 4248) (r 4 - 4248#64, 4256) := .head (by decide)
  have part : Part (r 4 - 40#64, 40) (r 4 - 4248#64, 4248) := by region
  have step : Since H [] (setTipParts c r) 0 m mid :=
    .changes (stores.parts (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), part⟩))
      (List.forall_mem_cons.mpr ⟨taken, List.forall_mem_singleton.mpr
        (taken_part stackTaken wide)⟩)
  replace vector := vector.past (S := [(r 4 - 4248#64, 4248)]) (.changes (stores.parts
    (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)) (List.forall_mem_singleton.mpr
      (taken_part stackTaken wide))) (List.forall_mem_singleton.mpr (offObject.mono wide))
        (List.forall_mem_singleton.mpr (offBlock.mono wide)) (by simp)
  have ⟨code, _⟩ := id saved
  have height := branch.1.height
  have code' := code .setTip
  have few : old.length < 2 ^ 60 := by have := vector.fit; rw [path_length] at this; omega
  have many : rest.length < 2 ^ 31 := by omega
  have form := height_form many
  have form' : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 rest.length + 1#64)) =
      BitVec.ofNat 64 (rest.length + 1) := by
    rw [← (height_form (n := rest.length + 1) (by omega)).1, BitVec.ofNat_add]
  have value {k : Nat} (less : k < 2 ^ 60) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have size := entries_between (a := a) (Nat.zero_le old.length) few
  rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at size
  x_run code' 65 144
  rw [form.1, form', size, value few, value (by omega)]
  have lt : rest.length < (e :: rest).length := Nat.lt_succ_self _
  have peak : (Branch.below (e :: rest) rest.length).tip = e.1 :=
    congrArg Branch.tip (below_top (es := e :: rest))
  have loop {n room : Nat} {b : Word} {ys : List Word} {heap : Memory} (turn : SetTurn p H fs
      c a cap (units (tipSize (e :: rest) old)) (e :: rest)
      ((old.path ++ List.replicate n 0#64).take (rest.length + 1)) r m b room rest.length ys heap)
      (v : Nat → Word) (g : Flags) (regs : SetRegs c r v) (v3 : v 3 = e.1) (v2 : v 2 = b)
      (v0 : v 0 = b + BitVec.ofNat 64 (8 * rest.length)) :=
    set_loop (f := f) (g := g) site rfl lt turn regs (v3.trans peak.symm) v2 v0
  refine leads_branch (fun more => ?_) fun less => ?_
  · have count : BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 old.length =
        BitVec.ofNat 64 (rest.length + 1 - old.length) := by
      rw [show rest.length + 1 = rest.length + 1 - old.length + old.length by omega,
        BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]
    x_run code'
    rw [count]
    have low : Part (r 4 + 18446744073709551568#64 - 4200#64, 4208) (r 4 - 4248#64, 4256) := by
      region
    have low2 : Part (r 4 + 18446744073709551568#64 - 4200#64, 4200) (r 4 - 4248#64, 4248) := by
      region
    refine leads_pause (known := fun h => Changes [(r 4 - 48#64, 8)] mid h ∧
      readLE h (r 4 - 48#64) 8 = 4639259#64 ∧ Linked p CoreActiveAMD64.image h ∧
        BranchAt (user p) (e :: rest) h) ⟨by region, by x_fact, by assumption, by assumption⟩ ?_
    clear code code' code2 branch
    rintro mid1 ⟨push, ret, code2, branch⟩
    have still : Frozen (user p) mid mid1 := changes_frozen (p := user p) push
      (by simpa using by region)
    have before : Since H [] [(r 4 - 4248#64, 4248)] 0 mid mid1 :=
      .changes (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
        (List.forall_mem_singleton.mpr (step.owned (taken_part stackTaken wide)))
    replace step := step.trans before (by simp)
      (List.forall_mem_singleton.mpr (.inl ⟨_, .tail _ (.head _), .refl⟩))
    replace vector := vector.past before (List.forall_mem_singleton.mpr (offObject.mono wide))
        (List.forall_mem_singleton.mpr (offBlock.mono wide)) (by simp)
    replace saved := saved.copied host still (changes_copy push (by simpa using by region))
    have used : H.Owned mid1 (r 4 + 18446744073709551568#64 - 4200#64) 4208 :=
      taken_part (step.owned stackTaken) low
    have one' := offObject.mono low
    have two' := offBlock.mono low
    have some' : 0 < rest.length + 1 - old.length := by omega
    x_heap (leads_chainGrow (n := rest.length + 1 - old.length) (xs := old.path) (c := c) (a := a)
      host code2 cover (vector := vector) (some := some') (small := small)
      (room := room.imp fun _ all => step.room _ all)) with q out same kept grown
    obtain ⟨b, room', vector, place, since⟩ := grown
    simp only [growParts, ↓readPut] at kept since
    have ⟨_, _, first, _, _, _, _, _, _, _, _⟩ := id vector
    have object : Shown (reads p) 8 (c, 24) := vector.object.toShown
    have frame : Part (r 4 - 32#64, 40) (r 4 - 4248#64, 4256) := by region
    replace saved := saved.copied host same (keeps_copy kept (taken_part (step.owned stackTaken)
      frame) (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨offBlock.symm.mono_right frame, offObject.symm.mono_right frame, by region⟩))
    replace place : b = a ∧ room' = cap ∨ Unused H m (b, 8 * room') := place.imp id fun new =>
      (new.since step)
    have off : Apart (r 4 - 4248#64, 4256) (b, 8 * room') := by
      rcases place with ⟨rfl, rfl⟩ | new
      · exact offBlock
      · exact (new.apart stackTaken).symm
    replace since := step.before since (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, .head _, .refl⟩, ⟨_, .tail _ (.head _), low2⟩⟩)
    rw [Nat.zero_add] at since
    have long : (old.path ++ List.replicate (rest.length + 1 - old.length) 0#64).length =
        rest.length + 1 := by
      rw [List.length_append, path_length, List.length_replicate]
      omega
    have turn := show SetTurn p H fs c a cap (units (tipSize (e :: rest) old)) (e :: rest)
        ((old.path ++ List.replicate (rest.length + 1 - old.length) 0#64).take (rest.length + 1)) r
        m b room' rest.length _ out from
      ⟨saved, by assumption, vector, off, place, since, long, fun j up less => by
        simp only [List.length_cons] at less
        omega, fun i _ => by rw [List.take_of_length_le (by omega)]⟩
    have height := branch.1.height
    have ⟨code, _⟩ := id saved
    have code' := code .setTip
    x_run code' 112
    rw [form.1]
    exact set_check site rfl lt turn ⟨by x_fact, by x_fact, by x_keeps, by x_fact⟩
      (Eq.trans (by x_fact) peak.symm) (by x_fact) (by x_fact) fun v g regs v3 =>
        loop turn v g regs (v3.trans peak)
  · x_run code' 70 112
    rw [value few, value (by omega)]
    have since : Since H [(a, 8 * cap)] (setTipParts c r) (units (tipSize (e :: rest) old)) m mid :=
      (step.parts (T := (a, 8 * cap) :: _) fun q mem => ⟨q, .tail _ mem, .refl⟩).loose
        (gone := [(a, 8 * cap)]) |>.less (Nat.zero_le _)
    refine leads_branch (fun same => ?_) fun shorter => ?_
    · have long : old.path.length = rest.length + 1 := by
        rw [path_length]
        omega
      have turn := show SetTurn p H fs c a cap (units (tipSize (e :: rest) old)) (e :: rest)
          ((old.path ++ List.replicate 0 0#64).take (rest.length + 1)) r m a cap rest.length
          old.path mid
          from ⟨saved, by assumption, vector, offBlock, .inl ⟨rfl, rfl⟩, since, long,
            fun j up less => by
              simp only [List.length_cons] at less
              omega, fun i _ => by
              rw [List.replicate_zero, List.append_nil, List.take_of_length_le (by omega)]⟩
      exact set_check site rfl lt turn ⟨by x_fact, by x_fact, by x_keeps, by x_fact⟩
        (Eq.trans (by x_fact) peak.symm) (by x_fact) (by x_fact) fun v g regs v3 =>
          loop turn v g regs (v3.trans peak)
    · have here : Owned (reads p) (writes p) 8 _ := vector.cell (i := rest.length) (by
        have := vector.fit
        rw [path_length] at this
        omega)
      obtain ⟨v, at_⟩ : ∃ v, old.path[rest.length]? = Option.some v :=
        ⟨_, List.getElem?_eq_getElem (by rw [path_length]; omega)⟩
      have item := items rest.length _ at_
      have size := vector.fit
      rw [path_length] at size
      x_run code' 112
      rw [entries_eight, ite_eq_right (offsets_ne (by omega) (by omega))]
      rw [← entries_eight] at here item
      x_run code' 96 121
      refine leads_pause (known := fun h => Changes [(c + 8#64, 8)] mid h ∧
        readLE h (c + 8#64) 8 = a + BitVec.ofNat 64 (8 * (rest.length + 1)) ∧
        BranchAt (user p) (e :: rest) h) ⟨by region, by x_fact, by assumption⟩ ?_
      clear code code' code2 branch
      rintro out ⟨stores, ended, still⟩
      obtain ⟨vector, cut⟩ := vector.cut (k := rest.length + 1) (by rw [path_length]; omega)
        stores ended
      have field : Part (c + 8#64, 8) (c, 24) := by region
      replace saved := saved.copied host (changes_frozen (p := user p) stores
        (by simpa using by region)) (changes_copy stores (List.forall_mem_singleton.mpr
          ((offObject.symm.mono field).mono_right (by region))))
      have since := since.after cut (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
      have long : (old.path.take (rest.length + 1)).length = rest.length + 1 := by
        rw [List.length_take, path_length]
        omega
      have turn := show SetTurn p H fs c a cap (units (tipSize (e :: rest) old)) (e :: rest)
          ((old.path ++ List.replicate 0 0#64).take (rest.length + 1)) r m a cap rest.length
          (old.path.take (rest.length + 1)) out
          from ⟨saved, still, vector, offBlock, .inl ⟨rfl, rfl⟩, since, long, fun j up less => by
            simp only [List.length_cons] at less
            omega, fun i _ => by rw [List.replicate_zero, List.append_nil]⟩
      refine leads_branch (fun meet => ?_) fun other => ?_
      · refine set_done site rfl lt turn ⟨by x_fact, by x_fact, by x_keeps, by x_fact⟩ ?_
        rw [List.getElem?_take, ite_eq_left (Nat.lt_succ_self _), at_, meet, peak]
      · have ⟨code, _⟩ := id saved
        have code' := code .setTip
        x_run code' 96
        exact loop turn _ _ ⟨by x_fact, by x_fact, by x_keeps, by x_fact⟩ (by x_fact) (by x_fact)
          (Eq.trans (by x_fact) (congrArg (a + ·) entries_eight))

end BtcLean.Impl.ISA.X86.Chain
