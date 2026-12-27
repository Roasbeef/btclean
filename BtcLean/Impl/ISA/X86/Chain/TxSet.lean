import BtcLean.Impl.ISA.RV64.Chain.TxSet
import BtcLean.Impl.ISA.X86.Chain.SetInsert
import BtcLean.Impl.ISA.X86.Chain.TxValues

/-!
  # The search for equal inputs in CheckTransaction in Core on x86-64

  The function adds the outpoint of every input to a set. The set is on its stack.

  Checked claims:
  * `txSetMade`: the function makes an empty set.
  * `txSetFill`: the loop comes to the rejection exactly if two inputs spend the same
    outpoint.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (InputAt Rows Shape SetAt Holds Later Since taken_part more_rows
  next_room next_rows)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs b : Word} {tx : Tx} {g : Flags} {post : State → Prop} {t : Shape}
  {key : Word → OutPoint} {ds : List OutPoint}

/-- What holds after the function has made the set. The set has the outpoints `ds`. -/
structure TxSetStage (p : Permissions) (H : Heap (UserData p)) (fs : Word)
    (c : Nat) (r : Nat → Word) (m : Memory) (ds : List OutPoint) (t : Shape)
    (key : Word → OutPoint) (u : Nat → Word) (heap : Memory) : Prop extends
    TxStage p H fs c r m u heap where
  /-- The set. -/
  set : SetAt (user p) H (r 4 - 208#64) t key m heap
  /-- Its outpoints. -/
  same : (t.list.map key).Perm ds
  /-- They are different. -/
  distinct : ds.Nodup

set_option maxRecDepth 65536 in
/-- The function makes an empty set. -/
theorem txSetMade (host : Host p lib fs) (site : TxSite p H tx r m)
    (stage : TxStage p H fs 0 r m u heap) (ends : TxEnds r m u)
    (next : ∀ u g heap, TxSetStage p H fs 0 r m [] .leaf (fun _ => .null) u heap →
      u 5 = r 7 → u 14 = readLE m (r 7) 8 → u 3 = readLE m (r 7 + 8#64) 8 →
      u 15 = r 4 - 216#64 →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 1309#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1240#64, u, g, heap, fs⟩ post := by
  have store (S : List (Word × Nat)) (mid : Memory) := stage.store (S := S) (mid := mid) site
  obtain ⟨link, _, stack, top, stackTaken, _, _, _, _, _, _⟩ := site
  obtain ⟨⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩, ⟨u4, u12, df⟩, later, step⟩ := stage
  obtain ⟨u5, u14, u3, _⟩ := ends
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .checkTransaction
  x_run code' 1309
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
    Changes [(r 4 - 208#64, 40)] heap fin ∧ Later (user p) m fin ∧
    readLE fin (r 4 - 208#64) 4 = 0#64 ∧ readLE fin (r 4 - 200#64) 8 = 0#64 ∧
    readLE fin (r 4 - 192#64) 8 = r 4 - 208#64 ∧ readLE fin (r 4 - 184#64) 8 = r 4 - 208#64)
    ⟨?_, by region, by assumption, by x_fact; rfl, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨saved, stores, later, color, root, first, last⟩
  have step := store _ fin stores (by simpa using by region)
  refine next _ _ _ ⟨⟨saved, ?_, later, step⟩, ?_, .refl _, .nil⟩ (by x_fact) (by x_fact)
    (by x_fact) (by x_fact)
  · constructor <;> x_fact
  · have own : Owned (reads p) (writes p) 8 (r 4 - 208#64, 40) := by region
    refine ⟨own, taken_part stackTaken (by region), ⟨color, ?_, ?_, ?_, rfl, 0, rfl⟩,
      ?_, ?_, ?_, .nil, ?_, .nil⟩
    · change readLE fin (r 4 - 208#64 + 8#64) 8 = 0#64
      x_fact
    · change readLE fin (r 4 - 208#64 + 16#64) 8 = r 4 - 208#64
      x_fact
    · change readLE fin (r 4 - 208#64 + 24#64) 8 = r 4 - 208#64
      x_fact
    all_goals simp [Shape.list]

/-- The caller's side of the insertion of the outpoint at `b`. -/
private theorem txSetSite {x : TxIn} {w : Nat → Word} {mid : Memory} (site : TxSite p H tx r m)
    (stage : TxSetStage p H fs ds.length r m ds t key u heap)
    (stores : Changes [(r 4 - 272#64, 8)] heap mid) (row : InputAt (user p) b x mid)
    (back : readLE mid (r 4 - 272#64) 8 = 8518584#64) (df : Forward w)
    (w4 : w 4 = r 4 + 18446744073709551344#64) (w7 : w 7 = r 4 + 18446744073709551400#64)
    (w6 : w 6 = b) (room : ∃ k, H.room m (k + (ds.length + 1))) :
    InsertSite p H (r 4 - 208#64) t key x.prevout [(r 4 - 4824#64, 4824)] ds.length w m mid := by
  replace w4 : w 4 = r 4 - 272#64 := w4.trans (by bv_omega)
  have step := stage.store site stores (by simpa using by region)
  obtain ⟨_, _, stack, top, stackTaken, _, _, _, _, _, _⟩ := site
  obtain ⟨⟨_, _, _, before⟩, set, _, _⟩ := stage
  have low : w 4 - 4184#64 = r 4 - 4456#64 := by rw [w4, BitVec.sub_sub]; rfl
  have own : H.Owned heap (r 4 - 272#64) 8 := before.owned (taken_part stackTaken (by region))
  refine ⟨by rw [w4, back, Canonical]; decide, df, ?_, ?_, ?_, ?_, step, ?_, ?_, ?_, ?_, ?_⟩
  · rw [low]
    region
  · rw [w4]
    region
  · rw [low]
    exact taken_part stackTaken (by region)
  · rw [w7]
    bv_omega
  · exact set.since (before.owned set.taken) (Since.changes stores (by simpa using own))
      (by simpa using taken_part stackTaken (by region)) (by simpa using by region)
  · rw [low]
    region
  · obtain ⟨shown, fixed⟩ := row.record.user
    rw [w6]
    exact ⟨(by region : Shown (reads p) 4 (b, 36)), (by region : Fixed (writes p) (b, 36))⟩
  · rw [w6]
    exact row.holds
  · obtain ⟨k, all⟩ := room
    exact ⟨k, step.room _ (by rwa [Nat.add_assoc, Nat.add_comm 1])⟩

set_option maxRecDepth 65536 in
/-- One round of the loop over the inputs. -/
theorem txSetAdd {x : TxIn} (host : Host p lib fs) (cover : SetCover p lib H)
    (site : TxSite p H tx r m) (stage : TxSetStage p H fs ds.length r m ds t key u heap)
    (row : InputAt (user p) b x heap) (u14 : u 14 = b) (u15 : u 15 = r 4 - 216#64)
    (room : ∃ k, H.room m (k + (ds.length + 1)))
    (equal : ∀ q g fin, TxSetStage p H fs (ds.length + 1) r m ds t key q fin → x.prevout ∈ ds →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 1327#64, q, g, fin, fs⟩ post)
    (next : ∀ q g fin t' key', TxSetStage p H fs (ds.length + 1) r m
        (ds ++ [x.prevout]) t' key' q fin →
      x.prevout ∉ ds → Keeps [3, 5, 14, 15] q u → q 13 = 1#64 →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 1296#64, q, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1309#64, u, g, heap, fs⟩ post := by
  have place := fun w mid => txSetSite (w := w) (mid := mid) (x := x) (b := b) site stage
  have store := fun mid => stage.store (S := [(r 4 - 272#64, 8)]) (mid := mid) site
  obtain ⟨link, _, stack, top, stackTaken, _, _, _, _, _, _⟩ := site
  obtain ⟨⟨saved, ⟨u4, u12, df⟩, later, step⟩, set, same, distinct⟩ := stage
  have code := saved.code
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .checkTransaction
  x_run code' 1309
  refine leads_pause (known := fun mid => Changes [(r 4 - 272#64, 8)] heap mid ∧
    readLE mid (r 4 - 272#64) 8 = 8518584#64 ∧ InputAt (user p) b x mid ∧
    InsertSaved p fs r m mid ∧ Later (user p) m mid)
    ⟨by region, by x_fact, by assumption, ?_, by assumption⟩ ?_
  · obtain ⟨_, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
    constructor <;> x_fact
  clear code' code later row saved
  rintro mid ⟨stores, back, row, saved, later⟩
  have code := saved.code
  x_heap (fun four seven six df => leads_setInsert host code cover
    (place _ mid stores row back df four seven six room)) with q out same' keeps ⟨moved, result⟩
  replace moved : Since H [] (t.list.map (·, 72) ++ [(r 4 - 208#64, 40), (r 4 - 4456#64, 4184)]) 1
      mid out := by
    simp only [insertRanges, ↓readPut] at moved
    rwa [show r 4 + 18446744073709551344#64 - 4184#64 = r 4 - 4456#64 by bv_omega,
      show r 4 + 18446744073709551408#64 = r 4 - 208#64 by bv_omega] at moved
  clear keeps place
  have begun := store mid stores (by simpa using by region)
  have pushed : Since H [] [(r 4 - 272#64, 8)] 0 heap mid := .changes stores (by
    simpa using step.owned (taken_part stackTaken (by region)))
  have set := set.since (step.owned set.taken) pushed
    (by simpa using taken_part stackTaken (by region)) (by simpa using by region)
  have frame : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine moved.copy (begun.owned (taken_part stackTaken (by region))) fun q mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      exact (set.gap (taken_part stackTaken (by region)) inside).symm
    · rcases List.mem_pair.mp mem with rfl | rfl <;> region
  replace saved := saved.copied host same' frame
  have step : Since H [] [(r 4 - 4824#64, 4824)] (ds.length + 1) m out := by
    refine begun.trans moved (by simp) fun q mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      exact .inr (set.new y inside)
    · refine .inl ⟨_, .head _, ?_⟩
      rcases List.mem_pair.mp mem with rfl | rfl <;> region
  clear frame stores begun pushed store
  have regs (v : Word) : TxRegs r (put q 13 v) := by constructor <;> x_fact
  have code' := saved.code .checkTransaction
  x_run code' 1296 1327
  rw [show r 4 + 18446744073709551408#64 = r 4 - 208#64 by bv_omega] at result
  rcases result with ⟨mem, flag, set⟩ | ⟨new, flag, t', key', set, perm⟩
  · rw [flag]
    refine leads_branch (fun _ => ?_) fun no => absurd (by decide) no
    exact equal _ _ _ ⟨⟨saved, regs _, later, step⟩, set, same, distinct⟩ (same.mem_iff.mp mem)
  · rw [flag]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    have new : x.prevout ∉ ds := fun mem => new (same.mem_iff.mpr mem)
    refine next _ _ _ t' key' ⟨⟨saved, regs _, later, step⟩, set, ?_, ?_⟩ new ?_ (by x_fact; rfl)
    · exact perm.trans ((List.Perm.cons _ same).trans (List.perm_append_singleton _ _).symm)
    · exact (List.perm_append_singleton _ _).nodup_iff.mpr (List.nodup_cons.mpr ⟨new, distinct⟩)
    · x_keeps

set_option maxRecDepth 65536 in
/-- The loop over the inputs. -/
theorem txSetFill {x : TxIn} {xs : List TxIn} {b last : Word} {ds : List OutPoint} {t : Shape}
    {key : Word → OutPoint} {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (cover : SetCover p lib H) (site : TxSite p H tx r m)
    (stage : TxSetStage p H fs ds.length r m ds t key u heap)
    (rows : Rows (user p) (InputAt (user p)) 104 b (x :: xs) m)
    (space : b.toNat + 104 * (x :: xs).length < 2 ^ 63)
    (u5 : u 5 = r 7) (u14 : u 14 = b) (u3 : u 3 = last) (u15 : u 15 = r 4 - 216#64)
    (end_ : last = b + BitVec.ofNat 64 (104 * (x :: xs).length))
    (room : ∃ k, H.room m (k + (ds ++ (x :: xs).map (·.prevout)).length))
    (equal : ∀ q g fin c ds' t key, TxSetStage p H fs c r m ds' t key q fin →
      c ≤ (ds ++ (x :: xs).map (·.prevout)).length → ds'.length < c →
      ¬(ds ++ (x :: xs).map (·.prevout)).Nodup →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 1327#64, q, g, fin, fs⟩ post)
    (next : ∀ q g fin t key, TxSetStage p H fs (ds ++ (x :: xs).map (·.prevout)).length r m
        (ds ++ (x :: xs).map (·.prevout)) t key q fin →
      q 5 = r 7 → q 13 = 1#64 →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 1861#64, q, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1309#64, u, g, heap, fs⟩ post := by
  have more (q : Nat → Word) : TxRegs r q → TxRegs r (put q 14 (b + 104#64)) := by
    rintro ⟨u4, u12, df⟩
    constructor <;> x_fact
  have length : (ds ++ (x :: xs).map (·.prevout)).length = ds.length + (xs.length + 1) := by simp
  have now := rows.frozen stage.later
  have repeated {q g fin} (stage : TxSetStage p H fs (ds.length + 1) r m ds t key q fin)
      (mem : x.prevout ∈ ds) :
      Leads p lib ⟨coreAMD64CheckTransactionBase + 1327#64, q, g, fin, fs⟩ post :=
    equal q g fin _ _ _ _ stage (by omega) (by omega) fun all =>
      (List.nodup_append.mp all).2.2 _ mem _ (.head _) rfl
  cases xs with
  | nil =>
    refine txSetAdd host cover site stage now.1 u14 u15 (by rwa [length] at room)
      (fun _ _ _ => repeated) ?_
    intro q g fin t' key' stage new keeps q13
    have code' := stage.saved.code .checkTransaction
    have at3 := (keeps 3 (by simp)).trans u3
    have at5 := (keeps 5 (by simp)).trans u5
    have at14 := (keeps 14 (by simp)).trans u14
    x_run code' 1861 1309
    refine leads_branch (fun _ => ?_) fun no => absurd end_ no
    refine next _ _ _ t' key' ?_ at5 q13
    rw [length]
    exact { stage with regs := more _ stage.regs }
  | cons y xs =>
    have assoc : ds ++ (x :: y :: xs).map (·.prevout) =
        ds ++ [x.prevout] ++ (y :: xs).map (·.prevout) := by simp
    refine txSetAdd host cover site stage now.1 u14 u15 ?_ (fun _ _ _ => repeated) ?_
    · obtain ⟨k, all⟩ := room
      refine ⟨k + (xs.length + 1), ?_⟩
      rwa [length, List.length_cons, show k + (ds.length + (xs.length + 1 + 1)) =
        k + (xs.length + 1) + (ds.length + 1) by omega] at all
    · intro q g fin t' key' stage' new keeps q13
      have code' := stage'.saved.code .checkTransaction
      have at3 := (keeps 3 (by simp)).trans u3
      have at5 := (keeps 5 (by simp)).trans u5
      have at14 := (keeps 14 (by simp)).trans u14
      have at15 := (keeps 15 (by simp)).trans u15
      x_run code' 1861 1309
      refine leads_branch (fun yes => absurd (end_.symm.trans yes) (more_rows (by decide) space))
        fun _ => ?_
      rw [assoc] at room equal next
      refine txSetFill (t := t') (key := key') (ds := ds ++ [x.prevout]) host cover site ?_
        rows.2 (next_room space) at5 rfl at3 at15 (end_.trans ?_) room equal next
      · rw [List.length_append]
        exact { stage' with regs := more _ stage'.regs }
      · rw [BitVec.add_assoc]
        exact next_rows
termination_by xs.length

end BtcLean.Impl.ISA.X86.Chain
