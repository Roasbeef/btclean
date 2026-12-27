import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Size

/-!
  # The loop over the transactions in CheckBlock of Core on RV64

  The function builds a new state on its stack for each transaction and calls
  `CheckTransaction`.

  Checked claims:
  * `transactions`: the function goes on if every transaction passes `CheckTransaction`.
    Else it comes to the reject path with a rejected state on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell a : Word} {params : PowParams} {b : BtcLean.Block} {c : Nat}
  {tx : Tx} {post : State → Prop}

/-- The state in the loop. The next pointer is `a`. -/
structure Walking (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (a : Word) (u : Nat → Word) (heap : Memory) : Prop extends
    Stage p lib H cell c r m u heap, Wish r u where
  /-- The end of the pointers. -/
  u21 : u 21 = readLE m (r 10 + 88#64) 8
  /-- The state for the transaction. -/
  u22 : u 22 = r 2 - 192#64
  /-- The reason in this state. -/
  u24 : u 24 = r 2 - 184#64
  /-- The short text of the reason. -/
  u26 : u 26 = r 2 - 168#64
  /-- The short text of the message. -/
  u27 : u 27 = r 2 - 136#64
  /-- The message in this state. -/
  slot : readLE heap (r 2 - 360#64) 8 = r 2 - 152#64
  /-- The next pointer. -/
  next : readLE heap (r 2 - 368#64) 8 = a

/-- The new state for a transaction. -/
structure NewState (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (heap : Memory) :
    Prop where
  /-- It has no verdict. -/
  fresh : FreshState p H (r 2 - 192#64) heap
  /-- The reason is empty. -/
  reason : StringAt p H (r 2 - 184#64) 0 [] heap
  /-- The message is empty. -/
  message : StringAt p H (r 2 - 152#64) 0 [] heap

set_option maxRecDepth 65536 in
/-- The new state. -/
theorem stateBuilt (site : Site p H params b r m) (now : Walking p lib H cell c r m a u heap)
    (ref : TxRefAt p a tx heap) :
    Leads p lib ⟨coreRV64CheckBlockBase + 690#64, u, heap⟩
      (Reached (coreRV64CheckBlockBase + 716#64) fun u heap =>
        Walking p lib H cell c r m a u heap ∧ NewState p H r heap ∧ u 25 = r 2 - 184#64 ∧
          u 11 = r 2 - 192#64 ∧ TxAt p (u 10) tx heap) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stack := site.stack
  have stackTaken := site.stackTaken
  clear site
  obtain ⟨⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩, ⟨u8, u18, u19⟩, u21, u22, u24, u26,
    u27, slot, next⟩ := now
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  obtain ⟨⟨shown, fixed⟩, d, ptr, object⟩ := ref
  have code' := code .checkBlock
  have host' := host
  obtain ⟨slot', slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  rv_run code' 716
  refine leads_pause (known := fun fin => Changes [(r 2 - 192#64, 72)] heap fin ∧
    Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin ∧ TxAt p d tx fin ∧
    readLE fin (r 2 - 192#64) 4 = 0#64 ∧ readLE fin (r 2 - 184#64) 8 = r 2 - 168#64 ∧
    readLE fin (r 2 - 176#64) 8 = 0#64 ∧ readLE fin (r 2 - 152#64) 8 = r 2 - 136#64 ∧
    readLE fin (r 2 - 144#64) 8 = 0#64)
    ⟨by region, by assumption, by assumption, by assumption, by assumption, by rv_fact; rfl,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨stores, host, code, later, object, mode, ptr1, size1, ptr2, size2⟩
  have step := store _ fin stores (by simpa using by region)
  have taken := step.1.owned stackTaken
  refine .done ⟨rfl, ⟨⟨?_, ?_, later, step.1, step.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_,
    ?_⟩, ?_, ?_, ?_⟩
  · constructor <;> rv_fact
  · constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · constructor <;> rv_fact
  case refine_11 =>
    refine ⟨by region, taken_part taken (by region), mode, ?_, ?_⟩ <;> rv_fact
  case refine_12 =>
    refine ⟨by rv_fact, r 2 - 168#64, by rv_fact, .inl ⟨rfl, by decide, by bv_omega⟩⟩
  case refine_13 =>
    refine ⟨by rv_fact, r 2 - 136#64, by rv_fact, .inl ⟨rfl, by decide, by bv_omega⟩⟩
  case refine_16 =>
    dsimp only
    rv_fact
    exact object
  all_goals rv_fact

/-- A transaction has failed. The state on the stack has the rejection. -/
structure Failed (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (tx : Tx) (u : Nat → Word) (heap : Memory) : Prop extends
    Stage p lib H cell c r m u heap where
  /-- The reason in the state for the transaction. -/
  u25 : u 25 = r 2 - 184#64
  /-- The pointer to the transaction. -/
  next : ∃ a, readLE heap (r 2 - 368#64) 8 = a ∧ TxRefAt p a tx heap
  /-- The rejection. -/
  rejected : RejectedState p H (r 2 - 192#64) 1#64 m heap
  /-- Its strings are short. -/
  short : ShortState (r 2 - 192#64) heap

set_option maxRecDepth 65536 in
/-- The call of `CheckTransaction`. -/
theorem called (site : Site p H params b r m) (cover : SetCover p lib H)
    (now : Walking p lib H cell c r m a u heap)
    (new : NewState p H r heap) (u25 : u 25 = r 2 - 184#64) (u11 : u 11 = r 2 - 192#64)
    (object : TxAt p (u 10) tx heap) (ref : TxRefAt p a tx heap) (small : tx.strippedSize < 2 ^ 62)
    (room : ∃ k, H.room m (k + (c + (tx.body.inputs.val.length + 3))))
    (failed : ¬tx.CheckTransaction → ∀ u heap,
      Failed p lib H cell (c + (tx.body.inputs.val.length + 3)) r m tx u heap →
      Leads p lib ⟨coreRV64CheckBlockBase + 726#64, u, heap⟩ post)
    (next : tx.CheckTransaction → ∀ u heap', Later p heap heap' →
      Walking p lib H cell (c + (tx.body.inputs.val.length + 3)) r m a u heap' →
      NewState p H r heap' →
      Leads p lib ⟨coreRV64CheckBlockBase + 658#64, u, heap'⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 716#64, u, heap⟩ post := by
  have stack := site.stack
  have stateGap := site.stateGap
  have stackTaken := now.step.owned site.stackTaken
  have texts := site.txTexts.frozen now.later
  have inverses := site.inverses.frozen now.later
  have money := site.money.frozen now.later
  have room := now.step.left room
  have first := now.step
  have fresh := now.fresh
  clear site
  obtain ⟨⟨saved, ⟨u2, u9, u20, kept⟩, later, _, _⟩, ⟨u8, u18, u19⟩, u21, u22, u24, u26,
    u27, slot, cursor⟩ := now
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have code' := code .checkBlock
  have host' := host
  obtain ⟨slot', slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have old : Later p heap heap := .refl
  have place (q : Nat → Word) (q1 : (q 1).toNat % 2 = 0) (q2 : q 2 = r 2 - 368#64)
      (q10 : q 10 = u 10) (q11 : q 11 = r 2 - 192#64) : TxSite p H tx q heap := by
    refine ⟨q1, ?_, ?_, ?_, ?_, ?_, texts, inverses, money, small⟩ <;> simp only [q2, q10, q11]
    · region
    · exact taken_part stackTaken (by region)
    · exact object
    · exact new.fresh
    · region
  obtain ⟨d, u10⟩ : ∃ d, u 10 = d := ⟨_, rfl⟩
  rv_run code' 724
  rv_heap (leads_checkTransaction (tx := tx) host code cover (place _ ?_ ?_ ?_ ?_))
    with q out same keeps ⟨judged, short⟩
  rw [show r 2 - 368#64 - 4816#64 = r 2 - 5184#64 by rw [BitVec.sub_sub]; rfl] at judged
  have still := fixed_copy old guardFixed
  have frame := taken_part stackTaken (show Part (r 2 - 120#64, 120) _ by region)
  have low := taken_part stackTaken (show Part (r 2 - 368#64, 176) _ by region)
  have mine := taken_part stackTaken (show Part (r 2 - 192#64, 72) _ by region)
  have total (S : List (Word × Nat)) (step : Since H [] S (tx.body.inputs.val.length + 3) heap out)
      (inside : ∀ q ∈ S, Part q (r 2 - 16752#64, 16752)) :
      Since H [] (ranges r) (c + (tx.body.inputs.val.length + 3)) m out ∧
        FreshState p H (r 11) out :=
    ⟨first.trans step (by simp) fun q mem => .inl ⟨_, by simp, inside q mem⟩,
      fresh.since step fun q mem => stateGap.mono (inside q mem)⟩
  rcases judged with ⟨ok, q10, step⟩ | ⟨bad, q10, step, rejected⟩
  · have both := total _ step (by simpa using by region)
    have copy := step.copy low (by simpa using by region)
    have copy' := step.copy frame (by simpa using by region)
    rv_run code' 658
    refine next ok _ out old ⟨⟨?_, ?_, later, both.1, both.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨new.fresh.since step (by simpa using by region), new.reason.since step ?_ ?_,
        new.message.since step ?_ ?_⟩
    · constructor <;> rv_fact
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact
    case refine_11 => exact taken_part mine (by region)
    case refine_12 => simpa using by region
    case refine_13 => exact taken_part mine (by region)
    case refine_14 => simpa using by region
    all_goals rv_fact
  · have both := total _ step (by simpa using ⟨by region, by region⟩)
    have copy := step.copy low (by simpa using ⟨by region, by region⟩)
    have copy' := step.copy frame (by simpa using ⟨by region, by region⟩)
    rv_run code' 726
    refine failed bad _ out ⟨⟨?_, ?_, later, both.1, both.2⟩, ?_, ⟨a, ?_, ref⟩,
      rejected.before first, short q10⟩
    · constructor <;> rv_fact
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The strings of the state are returned and the function goes to the next pointer. -/
theorem advanced {last : Word} (site : Site p H params b r m) (cover : SetCover p lib H)
    (now : Walking p lib H cell c r m a u heap) (new : NewState p H r heap)
    (end_ : readLE m (r 10 + 88#64) 8 = last)
    (next : ∀ u heap', Later p heap heap' → Walking p lib H cell c r m (a + 16#64) u heap' →
      Leads p lib ⟨if last = a + 16#64 then coreRV64CheckBlockBase + 896#64
        else coreRV64CheckBlockBase + 690#64, u, heap'⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 658#64, u, heap⟩ post := by
  have stack := site.stack
  have stackTaken := now.step.owned site.stackTaken
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stateGap := site.stateGap
  clear site
  obtain ⟨⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩, ⟨u8, u18, u19⟩, u21, u22, u24, u26,
    u27, slot, cursor⟩ := now
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have code' := code .checkBlock
  have host' := host
  obtain ⟨slot', slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have old : Later p heap heap := .refl
  have mine := taken_part stackTaken (show Part (r 2 - 368#64, 368) _ by region)
  have low : r 2 - 368#64 - 4128#64 = r 2 - 4496#64 := by rw [BitVec.sub_sub]; rfl
  have calls : H.Owned heap (r 2 - 368#64 - 4128#64) 4128 := by
    rw [low]
    exact taken_part stackTaken (by region)
  obtain ⟨_, reason, message⟩ := new
  rw [show r 2 - 152#64 = r 2 + 18446744073709551464#64 by bv_omega] at message
  rw [show r 2 - 184#64 = r 2 + 18446744073709551432#64 by bv_omega] at reason
  rv_run code'
  rv_heap (leads_dispose (n := 0) (bs := []) (p := p) (H := H) host code cover.heaps)
    with q mid same keeps step1
  rw [low] at step1
  have copy := step1.copy mine (by simpa using by region)
  have still := fixed_copy same guardFixed
  have reason := reason.since step1 (taken_part mine (by region)) (by simpa using by region)
  rv_run code'
  refine leads_pause (known := fun fin => Changes [(r 2 - 368#64, 8)] mid fin ∧
    Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin ∧ Later p heap fin ∧
    readLE fin (r 2 - 368#64) 8 = a + 16#64)
    ⟨by region, by assumption, by assumption, by assumption, by assumption, by rv_fact⟩ ?_
  rintro fin ⟨stores, host, code, later, old, cursor⟩
  have code' := code .checkBlock
  have step2 : Since H [] [(r 2 - 368#64, 8)] 0 mid fin := .changes stores (by
    simpa using taken_part (step1.owned mine) (by region))
  have reason := reason.since step2 (taken_part (step1.owned mine) (by region))
    (by simpa using by region)
  have calls := step2.owned (step1.owned calls)
  rv_heap (leads_dispose (n := 0) (bs := []) (p := p) (H := H) host code cover.heaps)
    with w out same keeps step3
  rw [low] at step3
  have copy3 := step3.copy (step2.owned (step1.owned mine)) (by simpa using by region)
  have still3 := fixed_copy same guardFixed
  rv_run code' 690 896
  have all := ((step1.parts (T := [(r 2 - 4496#64, 4496)]) (by simpa using by region)).trans step2
    (by simp) (by simpa using .inl (by region))).trans step3 (by simp)
    (by simpa using .inl (by region))
  have total := step.trans all (by simp) (by simpa using .inl (.inr (.inr (by region))))
  refine next w out (by assumption) ⟨⟨?_, ?_, by assumption, total, fresh.since all (by
    simpa using by region)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> rv_fact
  · constructor
    case kept => rv_keeps
    all_goals rv_fact
  · constructor <;> rv_fact
  all_goals rv_fact

/-- One round of the loop. -/
theorem stepped {last : Word} (site : Site p H params b r m) (cover : SetCover p lib H)
    (now : Walking p lib H cell c r m a u heap) (ref : TxRefAt p a tx heap)
    (end_ : readLE m (r 10 + 88#64) 8 = last) (small : tx.strippedSize < 2 ^ 62)
    (room : ∃ k, H.room m (k + (c + (tx.body.inputs.val.length + 3))))
    (failed : ¬tx.CheckTransaction → ∀ u heap,
      Failed p lib H cell (c + (tx.body.inputs.val.length + 3)) r m tx u heap →
      Leads p lib ⟨coreRV64CheckBlockBase + 726#64, u, heap⟩ post)
    (next : tx.CheckTransaction → ∀ u heap', Later p heap heap' →
      Walking p lib H cell (c + (tx.body.inputs.val.length + 3)) r m (a + 16#64) u heap' →
      Leads p lib ⟨if last = a + 16#64 then coreRV64CheckBlockBase + 896#64
        else coreRV64CheckBlockBase + 690#64, u, heap'⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 690#64, u, heap⟩ post := by
  refine ((stateBuilt site now ref).frozen now.saved.host.keep).bind ?_
  rintro ⟨_, w, mid⟩ ⟨⟨pc, now, new, w25, w11, object⟩, old⟩
  dsimp only at pc now new w25 w11 object old
  subst pc
  refine called site cover now new w25 w11 object (ref.frozen old) small room failed
    fun ok u heap' more now new => ?_
  exact advanced site cover now new end_ fun u fin last now =>
    next ok u fin ((old.trans more).trans last) now

/-- The number of requests of the calls. -/
def txCost (xs : List Tx) : Nat := (xs.map fun tx => tx.body.inputs.val.length + 3).sum

/-- The loop over the transactions. -/
theorem walked {xs : List Tx} {last : Word} (site : Site p H params b r m)
    (cover : SetCover p lib H) (now : Walking p lib H cell c r m a u heap)
    (rows : Rows p (TxRefAt p) 16 a (tx :: xs) heap)
    (space : a.toNat + 16 * (tx :: xs).length < 2 ^ 63)
    (end_ : readLE m (r 10 + 88#64) 8 = last)
    (behind : last = a + BitVec.ofNat 64 (16 * (tx :: xs).length))
    (small : ∀ y ∈ tx :: xs, y.strippedSize < 2 ^ 62)
    (room : ∃ k, H.room m (k + (c + txCost (tx :: xs))))
    (failed : ∀ y ∈ tx :: xs, ¬y.CheckTransaction → ∀ d u heap, d ≤ c + txCost (tx :: xs) →
      Failed p lib H cell d r m y u heap →
      Leads p lib ⟨coreRV64CheckBlockBase + 726#64, u, heap⟩ post)
    (next : (∀ y ∈ tx :: xs, y.CheckTransaction) → ∀ a u heap,
      Walking p lib H cell (c + txCost (tx :: xs)) r m a u heap →
      Leads p lib ⟨coreRV64CheckBlockBase + 896#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 690#64, u, heap⟩ post := by
  induction xs generalizing tx a u heap c with
  | nil =>
    have cost : txCost [tx] = tx.body.inputs.val.length + 3 := Nat.add_zero _
    rw [cost] at room next failed
    refine stepped site cover now rows.1 end_ (small tx (.head _)) room
      (fun bad u heap over => failed tx (.head _) bad _ u heap (le_refl _) over)
      fun ok u heap' _ now => ?_
    rw [ite_eq_left (show last = a + 16#64 from behind)]
    exact next (by simpa using ok) _ u heap' now
  | cons y xs ih =>
    have cost : c + txCost (tx :: y :: xs) =
        c + (tx.body.inputs.val.length + 3) + txCost (y :: xs) := (Nat.add_assoc ..).symm
    rw [cost] at room next failed
    refine stepped site cover now rows.1 end_ (small tx (.head _)) (room.imp fun k all => ?_)
      (fun bad u heap over => failed tx (.head _) bad _ u heap (Nat.le_add_right ..) over)
      fun ok u heap' old now => ?_
    · exact room_fewer (n := txCost (y :: xs)) (by rwa [Nat.add_assoc])
    rw [ite_eq_right fun eq => more_rows (by decide) space (behind.symm.trans eq)]
    refine ih now (rows.2.frozen old) (next_room space) (behind.trans ?_)
      (fun z mem => small z (.tail _ mem)) room (fun z mem => failed z (.tail _ mem))
      fun all => next (by simpa using ⟨ok, by simpa using all⟩)
    rw [BitVec.add_assoc]
    exact next_rows

/-- A transaction is not larger than its block. -/
theorem tx_small (few : b.txs.val.length < 2 ^ 64) (mem : tx ∈ b.txs.val) :
    tx.strippedSize ≤ b.strippedSize := by
  rw [size_parts few]
  have : wantedSize false tx ≤ (b.txs.val.map (wantedSize false)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem mem)
  exact Nat.le_trans this (Nat.le_add_left ..)

set_option maxRecDepth 65536 in
/-- The checks of all transactions. -/
theorem transactions (site : Site p H params b r m) (cover : SetCover p lib H)
    (stage : Stage p lib H cell c r m u heap) (wish : Wish r u)
    (ends : Ends r m b.txs.val.length u heap) (some : b.txs.val ≠ [])
    (room : ∃ k, H.room m (k + (c + txCost b.txs.val)))
    (failed : ¬b.AllCheckTransaction → ∀ tx d u heap, d ≤ c + txCost b.txs.val →
      Failed p lib H cell d r m tx u heap →
      Leads p lib ⟨coreRV64CheckBlockBase + 726#64, u, heap⟩ post)
    (next : b.AllCheckTransaction → ∀ u heap, Stage p lib H cell (c + txCost b.txs.val) r m u heap →
      Wish r u → u 22 = r 2 - 192#64 →
      Leads p lib ⟨coreRV64CheckBlockBase + 896#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 636#64, u, heap⟩ post := by
  have store (S : List (Word × Nat)) (mid : Memory) := stage.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stack := site.stack
  obtain ⟨_, start, first, last, space, rows⟩ := site.txs
  simp only [BitVec.add_assoc, addLiterals] at last
  have each (y : Tx) (mem : y ∈ b.txs.val) : y.strippedSize < 2 ^ 62 :=
    Nat.lt_of_le_of_lt (tx_small (by omega) mem) site.small
  unfold Block.AllCheckTransaction at failed next
  generalize b.txs.val = xs at *
  obtain ⟨tx, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  obtain ⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩ := stage
  obtain ⟨u8, u18, u19⟩ := wish
  obtain ⟨u22, u21, u26, u27, begin_⟩ := ends
  replace rows := rows.frozen later
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have code' := code .checkBlock
  have host' := host
  obtain ⟨slot', slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  rv_run code' 690
  refine leads_pause (known := fun fin => Changes [(r 2 - 360#64, 8)] heap fin ∧
    Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin ∧
    Rows p (TxRefAt p) 16 start (tx :: xs) fin ∧ readLE fin (r 2 - 360#64) 8 = r 2 - 152#64)
    ⟨by region, by assumption, by assumption, by assumption, by assumption, by rv_fact⟩ ?_
  rintro fin ⟨stores, host, code, later, rows, slot⟩
  have step := store _ fin stores (by simpa using by region)
  refine walked (c := c) (a := start) site cover ⟨⟨?_, ?_, later, step.1, step.2⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, slot, ?_⟩ rows space last rfl each room (fun y mem bad d u heap le over =>
      failed (fun all => bad (all y mem)) y d u heap le over) fun all a u heap now =>
      next all u heap now.toStage now.toWish now.u22
  · constructor <;> rv_fact
  · constructor
    case kept => rv_keeps
    all_goals rv_fact
  · constructor <;> rv_fact
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
