import BtcLean.Impl.ISA.RV64.Chain.SetInsert
import BtcLean.Impl.ISA.RV64.Chain.TxValues

/-!
  # The search for equal inputs in CheckTransaction in Core on RV64

  The function adds the outpoint of every input to a set. The set is on its stack.

  Checked claims:
  * `txSetMade`: the function makes an empty set.
  * `txSetFilled`: the loop comes to the rejection exactly if two inputs spend the same
    outpoint.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {post : State → Prop} {t : Shape}
  {key : Word → OutPoint} {ds : List OutPoint}

/-- What holds after the function has made the set. The set has the outpoints `ds`. -/
structure TxSetStage (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : Nat) (r : Nat → Word) (m : Memory) (ds : List OutPoint) (t : Shape)
    (key : Word → OutPoint) (u : Nat → Word) (heap : Memory) : Prop extends
    TxStage p lib H cell c r m u heap where
  /-- The set. -/
  set : SetAt p H (r 2 - 224#64) t key m heap
  /-- Its outpoints. -/
  same : (t.list.map key).Perm ds
  /-- They are different. -/
  distinct : ds.Nodup

set_option maxRecDepth 65536 in
/-- The function makes an empty set. -/
theorem txSetMade (site : TxSite p H tx r m) (stage : TxStage p lib H cell 0 r m u heap)
    (ends : TxEnds r m u)
    (next : ∀ u heap, TxSetStage p lib H cell 0 r m [] .leaf (fun _ => .null) u heap →
      u 9 = r 10 → u 22 = readLE m (r 10) 8 → u 8 = readLE m (r 10 + 8#64) 8 →
      u 21 = r 2 - 232#64 →
      Leads p lib ⟨coreRV64CheckTransactionBase + 802#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 776#64, u, heap⟩ post := by
  have store (S : List (Word × Nat)) (mid : Memory) := stage.store (S := S) (mid := mid) site
  obtain ⟨link, stack, stackTaken, _, _, _, _, _, _, _⟩ := site
  obtain ⟨saved, ⟨u2, u18, u19, kept⟩, later, step⟩ := stage
  obtain ⟨u9, u22, u8, _, _⟩ := ends
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
  have code' := code .checkTransaction
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  rv_run code' 802
  refine leads_pause (known := fun fin => TxSaved p lib cell r fin ∧
    Changes [(r 2 - 224#64, 40)] heap fin ∧ Later p m fin ∧
    readLE fin (r 2 - 224#64) 4 = 0#64 ∧ readLE fin (r 2 - 216#64) 8 = 0#64 ∧
    readLE fin (r 2 - 208#64) 8 = r 2 - 224#64 ∧ readLE fin (r 2 - 200#64) 8 = r 2 - 224#64)
    ⟨?_, by region, by assumption, by rv_fact; rfl, by rv_fact, by rv_fact,
      by rv_fact⟩ ?_
  · constructor <;> rv_fact
  rintro fin ⟨saved, stores, later, color, root, first, last⟩
  have step := store _ fin stores (by simpa using by region)
  refine next _ _ ⟨⟨saved, ?_, later, step⟩, ?_, .refl _, .nil⟩ (by rv_fact) (by rv_fact)
    (by rv_fact) (by rv_fact)
  · constructor
    case kept => rv_keeps
    all_goals rv_fact
  · refine ⟨by region, taken_part stackTaken (by region), ⟨color, ?_, ?_, ?_, rfl, 0, rfl⟩,
      ?_, ?_, ?_, .nil, ?_, .nil⟩
    · change readLE fin (r 2 - 224#64 + 8#64) 8 = 0#64
      rv_fact
    · change readLE fin (r 2 - 224#64 + 16#64) 8 = r 2 - 224#64
      rv_fact
    · change readLE fin (r 2 - 224#64 + 24#64) 8 = r 2 - 224#64
      rv_fact
    all_goals simp [Shape.list]

/-- The outpoint of an input. -/
theorem InputAt.holds {x : TxIn} (h : InputAt p b x m) : Holds b x.prevout m := ⟨h.txid, h.vout⟩

set_option maxRecDepth 65536 in
/-- One round of the loop over the inputs. -/
theorem txSetAdd {x : TxIn} (cover : SetCover p lib H) (site : TxSite p H tx r m)
    (stage : TxSetStage p lib H cell ds.length r m ds t key u heap) (row : InputAt p b x heap)
    (u22 : u 22 = b) (u21 : u 21 = r 2 - 232#64)
    (room : ∃ k, H.room m (k + (ds.length + 1)))
    (equal : ∀ q fin, TxSetStage p lib H cell (ds.length + 1) r m ds t key q fin → x.prevout ∈ ds →
      Leads p lib ⟨coreRV64CheckTransactionBase + 822#64, q, fin⟩ post)
    (next : ∀ q fin t' key', TxSetStage p lib H cell (ds.length + 1) r m
        (ds ++ [x.prevout]) t' key' q fin →
      x.prevout ∉ ds → Keeps [8, 9, 21, 22] q u → q 20 = 1#64 →
      Leads p lib ⟨coreRV64CheckTransactionBase + 794#64, q, fin⟩ post) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 802#64, u, heap⟩ post := by
  obtain ⟨link, stack, stackTaken, _, _, _, _, _, _, _⟩ := site
  obtain ⟨⟨saved, ⟨u2, u18, u19, kept⟩, later, step⟩, set, same, distinct⟩ := stage
  have code := saved.code
  have host := saved.host
  have code' := code .checkTransaction
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have holds := row.holds
  obtain ⟨shown, fixed⟩ := row.record
  have object := set.object
  have low : r 2 - 272#64 - 4192#64 = r 2 - 4464#64 := by
    rw [BitVec.sub_sub]
    rfl
  have place (w : Nat → Word) (w1 : w 1 = 6561546#64) (w2 : w 2 = r 2 - 272#64)
      (w10 : w 10 = r 2 - 232#64) (w11 : w 11 = b) :
      InsertSite p H (r 2 - 224#64) t key x.prevout [(r 2 - 4816#64, 4816)] ds.length w m heap := by
    refine ⟨by rw [w1]; decide, ?_, ?_, ?_, step, set, ?_, ?_, ?_, ?_⟩
    · rw [w2, low]
      region
    · rw [w2, low]
      exact taken_part stackTaken (by region)
    · rw [w10]
      rv_fact
    · rw [w2, low]
      region
    · rw [w11]
      exact ⟨by region, by region⟩
    · rwa [w11]
    · obtain ⟨k, all⟩ := room
      exact ⟨k, step.room _ (by rwa [Nat.add_assoc, Nat.add_comm 1])⟩
  rv_run code' 802
  rv_heap (fun one two ten eleven => leads_setInsert host code cover
    (place _ one two ten eleven)) with q out same' keeps ⟨moved, result⟩
  have moved : Since H [] (t.list.map (·, 72) ++ [(r 2 - 224#64, 40), (r 2 - 4464#64, 4192)]) 1
      heap out := by
    have top : insertRanges (r 2 - 224#64) t (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put u 11 b)
        10 (r 2 + 18446744073709551384#64)) 1 6561546#64) =
        t.list.map (·, 72) ++ [(r 2 - 224#64, 40), (r 2 - 4464#64, 4192)] := by
      rw [insertRanges, show Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put u 11 b)
        10 (r 2 + 18446744073709551384#64)) 1 6561546#64 2 = r 2 - 272#64 from u2, low]
    exact top ▸ moved
  clear keeps place
  have frame : Copy heap out (r 2 - 88#64) (r 2 - 88#64) 88 := by
    refine moved.copy (step.owned (taken_part stackTaken (by region))) fun q mem => ?_
    replace mem := List.mem_append.mp mem
    rcases mem with mem | mem
    · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      exact (set.gap (taken_part stackTaken (by region)) inside).symm
    · revert q
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by region, by region⟩
  replace saved := saved.copied host code frame (fixed_copy same' guardFixed)
  clear frame
  have step : Since H [] [(r 2 - 4816#64, 4816)] (ds.length + 1) m out := by
    refine step.trans moved (by simp) fun q mem => ?_
    replace mem := List.mem_append.mp mem
    rcases mem with mem | mem
    · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      exact .inr (set.new y inside)
    · refine .inl ⟨_, .head _, ?_⟩
      revert q
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by region, by region⟩
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
  rv_run code' 822 794
  refine leads_pause (known := fun fin => TxSaved p lib cell r fin ∧
    Changes [(r 2 - 248#64, 16)] out fin ∧ Later p m fin) ⟨?_, by region, by assumption⟩ ?_
  · constructor <;> rv_fact
  rintro fin ⟨saved, stores, later⟩
  have own : H.Owned out (r 2 - 248#64) 16 := step.owned (taken_part stackTaken (by region))
  have wrote : Since H [] [(r 2 - 248#64, 16)] 0 out fin := .changes stores (by simpa using own)
  have after {t' : Shape} {key' : Word → OutPoint}
      (set : SetAt p H (r 2 - 224#64) t' key' m out) :
      SetAt p H (r 2 - 224#64) t' key' m fin :=
    set.since (step.owned set.taken) wrote
      (by simpa using taken_part stackTaken (by region)) (by simpa using by region)
  replace step : Since H [] [(r 2 - 4816#64, 4816)] (ds.length + 1) m fin :=
    step.trans (d := 0) wrote (by simp) (by simpa using .inl (by region))
  have low : q 11 &&& 255#64 = ((q 11).setWidth 8).setWidth 64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, show (255#64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  rw [low]
  have regs (v : Word) : TxRegs cell r (Btcd.RiscV.put q 20 v) := by
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  rcases result with ⟨mem, flag, set⟩ | ⟨new, flag, t', key', set, perm⟩
  · rw [flag]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    exact equal _ _ ⟨⟨saved, regs _, later, step⟩, after set, same, distinct⟩ (same.mem_iff.mp mem)
  · rw [flag]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    have new : x.prevout ∉ ds := fun mem => new (same.mem_iff.mpr mem)
    refine next _ _ t' key' ⟨⟨saved, regs _, later, step⟩, after set, ?_, ?_⟩ new ?_ ?_
    · exact perm.trans ((List.Perm.cons _ same).trans (List.perm_append_singleton _ _).symm)
    · exact (List.perm_append_singleton _ _).nodup_iff.mpr (List.nodup_cons.mpr ⟨new, distinct⟩)
    · rv_keeps
    · rfl

set_option maxRecDepth 65536 in
/-- The loop over the inputs. -/
theorem txSetFill {x : TxIn} {xs : List TxIn} {b last : Word} {ds : List OutPoint} {t : Shape}
    {key : Word → OutPoint} {u : Nat → Word} {heap : Memory} (cover : SetCover p lib H)
    (site : TxSite p H tx r m) (stage : TxSetStage p lib H cell ds.length r m ds t key u heap)
    (rows : Rows p (InputAt p) 104 b (x :: xs) m)
    (space : b.toNat + 104 * (x :: xs).length < 2 ^ 63)
    (u9 : u 9 = r 10) (u22 : u 22 = b) (u8 : u 8 = last) (u21 : u 21 = r 2 - 232#64)
    (end_ : last = b + BitVec.ofNat 64 (104 * (x :: xs).length))
    (room : ∃ k, H.room m (k + (ds ++ (x :: xs).map (·.prevout)).length))
    (equal : ∀ q fin c ds' t key, TxSetStage p lib H cell c r m ds' t key q fin →
      c ≤ (ds ++ (x :: xs).map (·.prevout)).length → ds'.length < c →
      ¬(ds ++ (x :: xs).map (·.prevout)).Nodup →
      Leads p lib ⟨coreRV64CheckTransactionBase + 822#64, q, fin⟩ post)
    (next : ∀ q fin t key, TxSetStage p lib H cell (ds ++ (x :: xs).map (·.prevout)).length r m
        (ds ++ (x :: xs).map (·.prevout)) t key q fin →
      q 9 = r 10 → q 20 = 1#64 →
      Leads p lib ⟨coreRV64CheckTransactionBase + 1116#64, q, fin⟩ post) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 802#64, u, heap⟩ post := by
  have more (q : Nat → Word) : TxRegs cell r q →
      TxRegs cell r (Btcd.RiscV.put q 22 (b + 104#64)) := by
    rintro ⟨u2, u18, u19, kept⟩
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  have length : (ds ++ (x :: xs).map (·.prevout)).length = ds.length + (xs.length + 1) := by simp
  have now := rows.frozen stage.later
  have repeated {q fin} (stage : TxSetStage p lib H cell (ds.length + 1) r m ds t key q fin)
      (mem : x.prevout ∈ ds) : Leads p lib ⟨coreRV64CheckTransactionBase + 822#64, q, fin⟩ post :=
    equal q fin _ _ _ _ stage (by omega) (by omega) fun all =>
      (List.nodup_append.mp all).2.2 _ mem _ (.head _) rfl
  cases xs with
  | nil =>
    refine txSetAdd cover site stage now.1 u22 u21 (by rwa [length] at room)
      (fun _ _ => repeated) ?_
    intro q fin t' key' stage new keeps q20
    have code' := stage.saved.code .checkTransaction
    have at8 := (keeps 8 (by simp)).trans u8
    have at9 := (keeps 9 (by simp)).trans u9
    have at22 := (keeps 22 (by simp)).trans u22
    rv_run code' 1116 802
    refine leads_branch (fun _ => ?_) fun no => absurd end_ no
    refine next _ _ t' key' ?_ at9 q20
    rw [length]
    exact { stage with regs := more _ stage.regs }
  | cons y xs =>
    have assoc : ds ++ (x :: y :: xs).map (·.prevout) =
        ds ++ [x.prevout] ++ (y :: xs).map (·.prevout) := by simp
    refine txSetAdd cover site stage now.1 u22 u21 ?_ (fun _ _ => repeated) ?_
    · obtain ⟨k, all⟩ := room
      refine ⟨k + (xs.length + 1), ?_⟩
      rwa [length, List.length_cons, show k + (ds.length + (xs.length + 1 + 1)) =
        k + (xs.length + 1) + (ds.length + 1) by omega] at all
    · intro q fin t' key' stage' new keeps q20
      have code' := stage'.saved.code .checkTransaction
      have at8 := (keeps 8 (by simp)).trans u8
      have at9 := (keeps 9 (by simp)).trans u9
      have at21 := (keeps 21 (by simp)).trans u21
      have at22 := (keeps 22 (by simp)).trans u22
      rv_run code' 1116 802
      refine leads_branch (fun yes => absurd (end_.symm.trans yes) (more_rows (by decide) space))
        fun _ => ?_
      rw [assoc] at room equal next
      refine txSetFill (t := t') (key := key') (ds := ds ++ [x.prevout]) cover site ?_
        rows.2 (next_room space) at9 rfl at8 at21 (end_.trans ?_) room equal next
      · rw [List.length_append]
        exact { stage' with regs := more _ stage'.regs }
      · rw [BitVec.add_assoc]
        exact next_rows
termination_by xs.length

end BtcLean.Impl.ISA.RV64.Chain
