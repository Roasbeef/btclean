import BtcLean.Impl.ISA.RV64.Chain.Active.BranchPath
import BtcLean.Impl.ISA.RV64.Chain.Active.ChainGrow
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode

/-!
  # A new tip of the active chain in Core on RV64

  Checked claims:
  * `leads_setTip`: `CChain::SetTip` makes the active chain the path from the genesis block to the
    given entry. The old chain may be longer or shorter, and it may be another branch.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell c a b : Word}
  {cap room k d n : Nat} {es fs : Branch} {xs ys : List Word} {m heap : Memory} {r u : Nat → Word}

/-- The size of the new block of the active chain, if it gets one. -/
abbrev tipSize (es fs : Branch) : Nat := grownSize fs.path (es.length - fs.length)

/-- The vector at `c` is the path to the tip of the branch `es`. The function may have moved it. -/
def TipSet (p : Permissions) (H : Heap (Data p)) (c a : Word) (cap : Nat) (es : Branch) (d : Nat)
    (S : List (Word × Nat)) (m fin : Memory) : Prop :=
  ∃ b room, EntryVector p H c b room es.path fin ∧
    (b = a ∧ room = cap ∨ Unused H m (b, 8 * room)) ∧ Since H [(a, 8 * cap)] S d m fin

/-- The saved registers. -/
private def SetSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop :=
  Host p lib cell heap ∧ Linked p CoreChainRV64.image heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = readLE heap cell 8

/-- They survive a step that keeps the frame. -/
private theorem SetSaved.copied (saved : SetSaved p lib cell r m) (same : Frozen p m heap)
    (frame : Copy m heap (r 2 - 40#64) (r 2 - 40#64) 40) : SetSaved p lib cell r heap := by
  obtain ⟨host, code, s1, s8, s9, s18, sg⟩ := saved
  have guard : Copy m heap cell cell 8 := fixed_copy same host.guardFixed
  exact ⟨host.frozen same, code.frozen same, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact⟩

/-- The registers of the function. -/
private def SetRegs (cell c : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 48#64 ∧ u 9 = c ∧ u 18 = cell ∧
    Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r

/-- The goal of the function. -/
private abbrev SetDone (p : Permissions) (H : Heap (Data p)) (c a : Word) (cap : Nat) (es : Branch)
    (d : Nat) (r : Nat → Word) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64SetTipBase, r, m⟩ ((a, 8 * cap) :: [(c, 24), (r 2 - 4240#64, 4240)])
    fun _ fin => TipSet p H c a cap es d [(c, 24), (r 2 - 4240#64, 4240)] m fin

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem set_exit (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4240#64, 4240))
    (saved : SetSaved p lib cell r heap) (regs : SetRegs cell c r u)
    (set : TipSet p H c a cap es d [(c, 24), (r 2 - 4240#64, 4240)] m heap) :
    Leads p lib ⟨coreRV64SetTipBase + 92#64, u, heap⟩ (SetDone p H c a cap es d r m) := by
  obtain ⟨host, code, s1, s8, s9, s18, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨u2, u9, u18, kept⟩ := regs
  have code' := code .setTip
  rv_run code'
  rv_run code'
  exact handed_back link rfl (by rv_fact) (by rv_keeps) set.choose_spec.choose_spec.2.2.keeps set

/-- The state of the loop. The row `ys` has the entries of the branch `es` above the height `k`, and
from this height down it has those of `xs`. -/
private def SetTurn (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell c a : Word)
    (cap d : Nat) (es : Branch) (xs : List Word) (r : Nat → Word) (m : Memory) (b : Word)
    (room k : Nat) (ys : List Word) (heap : Memory) : Prop :=
  SetSaved p lib cell r heap ∧ BranchAt p es heap ∧ EntryVector p H c b room ys heap ∧
    Apart (r 2 - 4240#64, 4240) (b, 8 * room) ∧
    (b = a ∧ room = cap ∨ Unused H m (b, 8 * room)) ∧
    Since H [(a, 8 * cap)] [(c, 24), (r 2 - 4240#64, 4240)] d m heap ∧ ys.length = es.length ∧
    (∀ j, k < j → j < es.length → ys[j]? = some (es.below j).tip) ∧ ∀ i ≤ k, ys[i]? = xs[i]?

/-- If the row has the entry of the branch at the height `k`, the function is done. -/
private theorem set_done (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4240#64, 4240))
    (start : Host p lib cell m) (one : BranchAt p es m) (two : BranchAt p fs m)
    (old : xs = (fs.path ++ List.replicate n 0#64).take es.length) (lt : k < es.length)
    (turn : SetTurn p lib H cell c a cap d es xs r m b room k ys heap) (regs : SetRegs cell c r u)
    (meet : ys[k]? = some (es.below k).tip) :
    Leads p lib ⟨coreRV64SetTipBase + 92#64, u, heap⟩ (SetDone p H c a cap es d r m) := by
  obtain ⟨saved, branch, vector, off, place, since, size, above, low⟩ := turn
  rw [path_joined start one two old size lt above low meet] at vector
  exact set_exit link stack saved regs ⟨b, room, vector, place, since⟩

/-- The place of an entry in the form of the program. -/
private theorem word_place : BitVec.ofNat 64 k <<< 3 + b = b + BitVec.ofNat 64 (8 * k) := by
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 k = w
  bv_decide

set_option maxRecDepth 65536 in
/-- The comparison at the height `k`. -/
private theorem set_check (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4240#64, 4240))
    (start : Host p lib cell m) (one : BranchAt p es m) (two : BranchAt p fs m)
    (old : xs = (fs.path ++ List.replicate n 0#64).take es.length) (lt : k < es.length)
    (turn : SetTurn p lib H cell c a cap d es xs r m b room k ys heap) (regs : SetRegs cell c r u)
    (u8 : u 8 = (es.below k).tip) (u13 : u 13 = b) (u15 : u 15 = BitVec.ofNat 64 k)
    (loop : ∀ v : Nat → Word, SetRegs cell c r v → v 8 = (es.below k).tip → v 13 = b →
      v 15 = b + BitVec.ofNat 64 (8 * k) →
        Leads p lib ⟨coreRV64SetTipBase + 74#64, v, heap⟩ (SetDone p H c a cap es d r m)) :
    Leads p lib ⟨coreRV64SetTipBase + 82#64, u, heap⟩ (SetDone p H c a cap es d r m) := by
  have ⟨saved, branch, vector, off, place, since, size, above, low⟩ := id turn
  have ⟨host, code, _⟩ := id saved
  have ⟨u2, u9, u18, kept⟩ := id regs
  have here := vector.cell (i := k) (by have := vector.fit; omega)
  obtain ⟨v, at_⟩ : ∃ v, ys[k]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have item := vector.items k v at_
  rw [← word_place] at here item
  have code' := code .setTip
  rv_run code'
  by_cases meet : v = (es.below k).tip
  · rw [ite_eq_left meet]
    exact set_done link stack start one two old lt turn
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (at_.trans (congrArg some meet))
  · rw [ite_eq_right meet]
    exact loop _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)
      (Eq.trans (by rv_fact) word_place)

set_option maxRecDepth 65536 in
/-- The loop from the store at the height `k` on. -/
private theorem set_loop (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4240#64, 4240))
    (start : Host p lib cell m) (one : BranchAt p es m) (two : BranchAt p fs m)
    (old : xs = (fs.path ++ List.replicate n 0#64).take es.length) (lt : k < es.length)
    (turn : SetTurn p lib H cell c a cap d es xs r m b room k ys heap) (regs : SetRegs cell c r u)
    (u8 : u 8 = (es.below k).tip) (u13 : u 13 = b)
    (u15 : u 15 = b + BitVec.ofNat 64 (8 * k)) :
    Leads p lib ⟨coreRV64SetTipBase + 74#64, u, heap⟩ (SetDone p H c a cap es d r m) := by
  induction k using Nat.strong_induction_on generalizing u ys heap with
  | _ k ih =>
  obtain ⟨saved, branch, vector, off, place, since, size, above, low⟩ := turn
  have ⟨host, code, _⟩ := id saved
  have ⟨u2, u9, u18, kept⟩ := id regs
  have fit := vector.fit
  have small := vector.small
  unfold largeLimit at small
  have here := vector.cell (i := k) (by omega)
  have inside : Part (b + BitVec.ofNat 64 (8 * k), 8) (b, 8 * room) := part_slice (by omega)
  have code' := code .setTip
  obtain ⟨t, tip⟩ : ∃ t, (es.below k).tip = t := ⟨_, rfl⟩
  rw [tip] at u8
  rv_run code' 76
  refine leads_pause (known := fun e => Changes [(b + BitVec.ofNat 64 (8 * k), 8)] heap e ∧
    readLE e (b + BitVec.ofNat 64 (8 * k)) 8 = t ∧ BranchAt p es e)
    ⟨by region, by rv_fact; simp, by assumption⟩ ?_
  rintro mid ⟨stores, value, still⟩
  replace branch := still
  have same : Frozen p heap mid := changes_frozen stores (List.forall_mem_singleton.mpr here.write)
  obtain ⟨vector, step⟩ := vector.set (by omega) stores value
  replace saved := saved.copied same (changes_copy stores (List.forall_mem_singleton.mpr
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
  have links := part.1.links.shown
  have previous := part.1.previous
  rw [Branch.tip] at tip
  subst tip
  have ⟨host, code, _⟩ := id saved
  have code' := code .setTip
  rv_run code' 80 92
  cases k with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj length)
    rw [Branch.tip, ite_eq_left rfl]
    have done : ys.set 0 e.1 = es.path := List.ext_getElem? fun j => by
      by_cases more : j < es.length
      · rw [above' j (Nat.zero_le j) more, path_at more]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [path_length]; omega)]
    rw [done] at vector
    exact set_exit link stack saved ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
      ⟨b, room, vector, place, since⟩
  | succ k =>
    have lower : es.below k = rest := by
      rw [← below_below (Nat.le_succ k) lt, cut, below_cons (by simp at length; omega)]
      have top := below_top (es := rest)
      rwa [Nat.succ.inj length, Nat.add_sub_cancel] at top
    have live := (branch.below k).live saved.1 (by
      rw [lower]
      exact fun none => by simp [none] at length)
    rw [lower] at live
    rw [ite_eq_right live]
    have lt' := Nat.lt_of_succ_lt lt
    have height := (branch.below k)
    rw [lower] at height
    obtain ⟨f, more, rfl⟩ := List.exists_cons_of_length_eq_add_one (Nat.succ.inj length)
    have links' := height.1.links.shown
    replace height := height.1.height
    rw [show more.length = k by simpa using length] at height
    have form := height_form (n := k) (by omega)
    rw [Branch.tip]
    have code' := saved.2.1 .setTip
    rv_run code' 82
    rw [form.1]
    have turn' : SetTurn p lib H cell c a cap d es xs r m b room k (ys.set (k + 1) e.1) mid :=
      ⟨saved, branch, vector, off, place, since, size', fun j more lt => above' j more lt,
        fun i le => low' i (by omega)⟩
    exact set_check link stack start one two old lt' turn'
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rw [lower, Branch.tip]; rv_fact)
      (by rv_fact) (by rv_fact) fun v regs v8 v13 v15 => ih k (Nat.lt_succ_self k) lt' turn' regs
        v8 v13 v15

set_option maxRecDepth 65536 in
/-- `SetTip` makes the active chain at A0 the path to the entry at A1. Here `fs` is the branch of
the old active chain. -/
theorem leads_setTip (host : Host p lib cell m) (code : Linked p CoreChainRV64.image m)
    (code2 : Linked p CoreActiveRV64.image m) (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4240#64, 4240))
    (stackTaken : H.Owned m (r 2 - 4240#64) 4240) (vector : EntryVector p H c a cap fs.path m)
    (offObject : Apart (r 2 - 4240#64, 4240) (c, 24))
    (offBlock : Apart (r 2 - 4240#64, 4240) (a, 8 * cap)) (one : BranchAt p es m)
    (two : BranchAt p fs m) (real : es ≠ []) (small : tipSize es fs ≤ largeLimit)
    (room : ∃ k, H.room m (k + units (tipSize es fs))) (r10 : r 10 = c) (r11 : r 11 = es.tip) :
    Leads p lib ⟨coreRV64SetTipBase, r, m⟩
      (Handed H ⟨coreRV64SetTipBase, r, m⟩ ((a, 8 * cap) :: [(c, 24), (r 2 - 4240#64, 4240)])
        fun _ fin => TipSet p H c a cap es (units (tipSize es fs))
          [(c, 24), (r 2 - 4240#64, 4240)] m fin) := by
  obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil real
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨object, taken, first, last, edge, fit, limit, own, live, gap, items⟩ := vector
  have bound := small
  unfold tipSize grownSize at bound
  rw [path_length] at bound last
  unfold largeLimit at bound
  rw [List.length_cons] at bound
  have links := one.1.links.shown
  have height := one.1.height
  rw [Branch.tip] at r11
  have code' := code .setTip
  have start := fun _ : Unit => And.intro host (And.intro one two)
  rv_run code' 46
  refine leads_pause (known := fun e' => Changes [(r 2 - 48#64, 48)] m e' ∧
    SetSaved p lib cell r e' ∧ Linked p CoreActiveRV64.image e' ∧ BranchAt p (e :: rest) e')
    ⟨by region, ⟨by assumption, by assumption, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact⟩, by assumption, by assumption⟩ ?_
  rintro mid ⟨stores, saved, code2, branch⟩
  have part : Part (r 2 - 48#64, 48) (r 2 - 4240#64, 4240) := by region
  have step : Since H [] [(c, 24), (r 2 - 4240#64, 4240)] 0 m mid :=
    .changes (stores.parts (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), part⟩))
      (List.forall_mem_cons.mpr ⟨taken, List.forall_mem_singleton.mpr stackTaken⟩)
  replace vector := vector.past (S := [(r 2 - 4240#64, 4240)]) (.changes (stores.parts
    (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)) (List.forall_mem_singleton.mpr stackTaken))
      (List.forall_mem_singleton.mpr offObject) (List.forall_mem_singleton.mpr offBlock) (by simp)
  have ⟨host, code, _⟩ := id saved
  have ⟨_, _, first, last, edge, _, _, _, _, _, _⟩ := id vector
  rw [path_length] at last
  have height := branch.1.height
  have links := branch.1.links.shown
  have code' := code .setTip
  have few : fs.length < 2 ^ 60 := by have := vector.fit; rw [path_length] at this; omega
  have many : rest.length < 2 ^ 31 := by omega
  have form := height_form many
  have form' : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 rest.length + 1#64)) =
      BitVec.ofNat 64 (rest.length + 1) := by
    rw [← (height_form (n := rest.length + 1) (by omega)).1, BitVec.ofNat_add]
  have value {k : Nat} (less : k < 2 ^ 60) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have size := entries_between (a := a) (Nat.zero_le fs.length) few
  rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at size
  rw [form.1, form', size]
  rv_run code' 50 116
  rw [value few, value (by omega)]
  have lt : rest.length < (e :: rest).length := Nat.lt_succ_self _
  have top : (Branch.below (e :: rest) rest.length).tip = e.1 :=
    congrArg Branch.tip (below_top (es := e :: rest))
  have loop {n room : Nat} {b : Word} {ys : List Word} {heap : Memory} (turn : SetTurn p lib H cell
      c a cap (units (tipSize (e :: rest) fs)) (e :: rest)
      ((fs.path ++ List.replicate n 0#64).take (rest.length + 1)) r m b room rest.length ys heap)
      (v : Nat → Word) (regs : SetRegs cell c r v) (v8 : v 8 = e.1) (v13 : v 13 = b)
      (v15 : v 15 = b + BitVec.ofNat 64 (8 * rest.length)) :=
    set_loop link stack (start ()).1 (start ()).2.1 (start ()).2.2 rfl lt turn regs
      (v8.trans top.symm) v13 v15
  refine leads_branch (fun more => ?_) fun less => ?_
  · have count : BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 fs.length =
        BitVec.ofNat 64 (rest.length + 1 - fs.length) := by
      rw [show rest.length + 1 = rest.length + 1 - fs.length + fs.length by omega, BitVec.ofNat_add,
        BitVec.add_sub_cancel, Nat.add_sub_cancel]
    rv_run code'
    rw [count]
    have low : Part (r 2 - 48#64 - 4192#64, 4192) (r 2 - 4240#64, 4240) := by region
    have low2 : Part (r 2 + 18446744073709551568#64 - 4192#64, 4192) (r 2 - 4240#64, 4240) := by
      region
    have used : H.Owned mid (r 2 + 18446744073709551568#64 - 4192#64) 4192 :=
      taken_part (step.owned stackTaken) low2
    have one' := offObject.mono low
    have two' := offBlock.mono low
    have some' : 0 < rest.length + 1 - fs.length := by omega
    rv_heap (leads_chainGrow (n := rest.length + 1 - fs.length) (xs := fs.path) (c := c) (a := a)
      (cell := cell) host code2 cover moves (vector := vector) (some := some') (small := small)
      (room := room.imp fun _ all => step.room _ all)) with q out same kept grown
    obtain ⟨b, wide, vector, place, since⟩ := grown
    have ⟨_, _, first, _, _, _, _, _, _, _, _⟩ := id vector
    replace saved := saved.copied same (keeps_copy kept (taken_part (step.owned stackTaken)
      (by region)) (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨offBlock.symm.mono_right (by region), offObject.symm.mono_right (by region),
          by region⟩))
    replace place : b = a ∧ wide = cap ∨ Unused H m (b, 8 * wide) := place.imp id fun new =>
      (new.since step)
    have off : Apart (r 2 - 4240#64, 4240) (b, 8 * wide) := by
      rcases place with ⟨rfl, rfl⟩ | new
      · exact offBlock
      · exact (new.apart stackTaken).symm
    replace since := step.before since (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, .head _, .refl⟩, ⟨_, .tail _ (.head _), low2⟩⟩)
    rw [Nat.zero_add] at since
    have long : (fs.path ++ List.replicate (rest.length + 1 - fs.length) 0#64).length =
        rest.length + 1 := by
      rw [List.length_append, path_length, List.length_replicate]
      omega
    have turn := show SetTurn p lib H cell c a cap (units (tipSize (e :: rest) fs)) (e :: rest)
        ((fs.path ++ List.replicate (rest.length + 1 - fs.length) 0#64).take (rest.length + 1)) r m
        b wide rest.length _ out from
      ⟨saved, by assumption, vector, off, place, since, long, fun j up less => by
        simp only [List.length_cons] at less
        omega, fun i _ => by rw [List.take_of_length_le (by omega)]⟩
    have height := branch.1.height
    have ⟨host, code, _⟩ := id saved
    have code' := code .setTip
    rv_run code' 82
    rw [form.1]
    exact set_check link stack (start ()).1 (start ()).2.1 (start ()).2.2 rfl lt turn
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (Eq.trans (by rv_fact) top.symm)
      (by rv_fact) (by rv_fact) fun v regs v8 => loop turn v regs (v8.trans top)
  · rv_run code' 54 82
    rw [value few, value (by omega)]
    have since : Since H [(a, 8 * cap)] [(c, 24), (r 2 - 4240#64, 4240)]
        (units (tipSize (e :: rest) fs)) m mid := (step.parts (T := (a, 8 * cap) :: _)
      fun q mem => ⟨q, .tail _ mem, .refl⟩).loose (gone := [(a, 8 * cap)]) |>.less (Nat.zero_le _)
    refine leads_branch (fun same => ?_) fun shorter => ?_
    · have long : fs.path.length = rest.length + 1 := by
        rw [path_length]
        omega
      have turn := show SetTurn p lib H cell c a cap (units (tipSize (e :: rest) fs)) (e :: rest)
          ((fs.path ++ List.replicate 0 0#64).take (rest.length + 1)) r m a cap rest.length
          fs.path mid
          from ⟨saved, by assumption, vector, offBlock, .inl ⟨rfl, rfl⟩, since, long,
            fun j up less => by
              simp only [List.length_cons] at less
              omega, fun i _ => by
              rw [List.replicate_zero, List.append_nil, List.take_of_length_le (by omega)]⟩
      exact set_check link stack (start ()).1 (start ()).2.1 (start ()).2.2 rfl lt turn
        ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (Eq.trans (by rv_fact) top.symm)
        (by rv_fact) (by rv_fact) fun v regs v8 => loop turn v regs (v8.trans top)
    · have here := vector.cell (i := rest.length) (by
        have := vector.fit
        rw [path_length] at this
        omega)
      obtain ⟨v, at_⟩ : ∃ v, fs.path[rest.length]? = Option.some v :=
        ⟨_, List.getElem?_eq_getElem (by rw [path_length]; omega)⟩
      have item := vector.items rest.length _ at_
      have size := vector.fit
      rw [path_length] at size
      rw [← word_place] at here item
      have object := vector.object
      rv_run code' 82
      rw [ite_eq_right (by
        rw [word_place]
        exact offsets_ne (by omega) (by omega))]
      rv_run code' 74 92
      rw [word_place]
      refine leads_pause (known := fun e' => Changes [(c + 8#64, 8)] mid e' ∧
        readLE e' (c + 8#64) 8 = a + BitVec.ofNat 64 (8 * (rest.length + 1)) ∧
        BranchAt p (e :: rest) e') ⟨by region, by rv_fact; exact word_place, by assumption⟩ ?_
      rintro out ⟨stores, ended, still⟩
      obtain ⟨vector, cut⟩ := vector.cut (k := rest.length + 1) (by rw [path_length]; omega)
        stores ended
      have field : Part (c + 8#64, 8) (c, 24) := by region
      replace saved := saved.copied (changes_frozen stores (by simpa using by region))
        (changes_copy stores (List.forall_mem_singleton.mpr
          ((offObject.symm.mono field).mono_right (by region))))
      have since := since.after cut (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
      have long : (fs.path.take (rest.length + 1)).length = rest.length + 1 := by
        rw [List.length_take, path_length]
        omega
      have turn := show SetTurn p lib H cell c a cap (units (tipSize (e :: rest) fs)) (e :: rest)
          ((fs.path ++ List.replicate 0 0#64).take (rest.length + 1)) r m a cap rest.length
          (fs.path.take (rest.length + 1)) out
          from ⟨saved, still, vector, offBlock, .inl ⟨rfl, rfl⟩, since, long, fun j up less => by
            simp only [List.length_cons] at less
            omega, fun i _ => by rw [List.replicate_zero, List.append_nil]⟩
      by_cases meet : v = e.1
      · rw [ite_eq_left meet]
        refine set_done link stack (start ()).1 (start ()).2.1 (start ()).2.2 rfl lt turn
          ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ ?_
        rw [List.getElem?_take, ite_eq_left (Nat.lt_succ_self _), at_, meet, top]
      · rw [ite_eq_right meet]
        exact loop turn _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact)
          (by rv_fact) (by rv_fact)

end BtcLean.Impl.ISA.RV64.Chain
