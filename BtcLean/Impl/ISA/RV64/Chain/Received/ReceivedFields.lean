import BtcLean.Impl.ISA.RV64.Chain.MostWork.Selecting
import BtcLean.Impl.ISA.RV64.Chain.Received.Counted
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedStatus
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode

/-!
  # The fields of the new block in `ReceivedBlockTransactions` of Core on RV64

  Checked claims:
  * `leads_receivedFields`: the function sets the number of transactions, the place of the block
    on disk and the status.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell chainman block e pos begin_ end_ par : Word}
  {seg x st : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- `ReceivedBlockTransactions` sets the number of transactions of the block at A2, its place
on disk and its status. The number of transactions up to the block is zero, or it is correct
already. -/
theorem leads_receivedFields {T prev : Word → Word}
    (host : Host p lib cell m) (code : ChainCode p m)
    (frame : Owned p.readable p.writable 16 (r 2 - 400#64, 400))
    (r10 : r 10 = chainman) (r11 : r 11 = block) (r12 : r 12 = e) (r13 : r 13 = pos)
    (vtx : Shown p.readable 8 (block + 80#64, 16))
    (first : readLE m (block + 80#64) 8 = begin_) (last : readLE m (block + 88#64) 8 = end_)
    (place : Shown p.readable 4 (pos, 8)) (entry : Owned p.readable p.writable 8 (e, 152))
    (apart : Apart (r 2 - 400#64, 400) (e, 152))
    (posOff : Apart (r 2 - 400#64, 400) (pos, 8)) (posOff' : Apart (e, 152) (pos, 8))
    (up : readLE m (e + 8#64) 8 = prev e)
    (parent : prev e ≠ 0#64 → Shown p.readable 8 (prev e + 80#64, 8) ∧
      readLE m (prev e + 80#64) 8 = T (prev e) ∧ Apart (r 2 - 400#64, 400) (prev e + 80#64, 8) ∧
        Apart (e, 152) (prev e + 80#64, 8))
    (count : readLE m (e + 80#64) 8 = T e)
    (settled : T e = 0#64 ∨ T e = countAt (fun _ => ((end_ - begin_).sshiftRight 4).setWidth 32
      |>.setWidth 64) prev T e)
    (params : Shown p.readable 8 (chainman + 1832#64, 8))
    (value : readLE m (chainman + 1832#64) 8 = par)
    (paramsOff : Apart (r 2 - 400#64, 400) (chainman + 1832#64, 8))
    (paramsOff' : Apart (e, 152) (chainman + 1832#64, 8))
    (segwit : Shown p.readable 4 (par + 136#64, 4)) (at_ : readLE m (par + 136#64) 4 = seg)
    (segOff : Apart (r 2 - 400#64, 400) (par + 136#64, 4))
    (segOff' : Apart (e, 152) (par + 136#64, 4))
    (height : readLE m (e + 24#64) 4 = x) (status : readLE m (e + 88#64) 4 = st)
    (next : ∀ (u : Nat → Word) (heap : Memory),
      Changes [(r 2 - 400#64, 400), (e, 152)] m heap →
      readLE heap (e + 72#64) 4 = (((end_ - begin_).sshiftRight 4).setWidth 32).setWidth 64 →
      readLE heap (e + 28#64) 4 = readLE m pos 4 →
      readLE heap (e + 32#64) 4 = readLE m (pos + 4#64) 4 → readLE heap (e + 36#64) 4 = 0#64 →
      readLE heap (e + 88#64) 4 =
        receivedStatus (decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt)) st →
      u 2 = r 2 - 400#64 → u 9 = e → u 21 = chainman → u 25 = cell →
      Keeps [3, 4, 18, 19, 20, 22, 23, 24, 26, 27] u r →
      readLE heap (r 2 - 376#64) 8 = e → readLE heap (r 2 - 104#64) 8 = readLE m cell 8 →
      readLE heap (r 2 - 8#64) 8 = r 1 → readLE heap (r 2 - 16#64) 8 = r 8 →
      readLE heap (r 2 - 24#64) 8 = r 9 → readLE heap (r 2 - 32#64) 8 = r 18 →
      readLE heap (r 2 - 40#64) 8 = r 19 → readLE heap (r 2 - 48#64) 8 = r 20 →
      readLE heap (r 2 - 56#64) 8 = r 21 → readLE heap (r 2 - 64#64) 8 = r 22 →
      readLE heap (r 2 - 72#64) 8 = r 23 → readLE heap (r 2 - 80#64) 8 = r 24 →
      readLE heap (r 2 - 88#64) 8 = r 25 → readLE heap (r 2 - 96#64) 8 = r 26 →
        Leads p lib ⟨coreRV64ReceivedBlockBase + 260#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase, r, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .receivedBlock
  rv_run code' 62
  refine leads_pause (known := fun heap => Changes [(r 2 - 400#64, 400), (e + 72#64, 4)] m heap ∧
    readLE heap (e + 72#64) 4 = (((end_ - begin_).sshiftRight 4).setWidth 32).setWidth 64 ∧
    readLE heap (r 2 - 376#64) 8 = e ∧ readLE heap (r 2 - 104#64) 8 = readLE m cell 8 ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
    readLE heap (r 2 - 72#64) 8 = r 23 ∧ readLE heap (r 2 - 80#64) 8 = r 24 ∧
    readLE heap (r 2 - 88#64) 8 = r 25 ∧ readLE heap (r 2 - 96#64) 8 = r 26 ∧
    Host p lib cell heap ∧ ChainCode p heap)
    ⟨by region, by
        refine Eq.trans (b := (BitVec.setWidth 32
          (BitVec.sshiftRight (end_ - begin_) 4 >>> 0)).setWidth 64) (by rv_fact) ?_
        rw [BitVec.ushiftRight_zero],
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by assumption, by assumption⟩ ?_
  intro heap ⟨stores, total, name, sg, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26,
    host, code⟩
  have kept {a : Word} {n : Nat} (frameOff : Apart (r 2 - 400#64, 400) (a, n))
      (entryOff : Apart (e, 152) (a, n)) : Copy m heap a a n :=
    changes_copy stores (List.forall_mem_cons.mpr ⟨frameOff, List.forall_mem_singleton.mpr
      (entryOff.mono (.at_ (s := (e, 152)) 72#64 4 (Nat.le_of_ble_eq_true rfl)))⟩)
  have field (o k : Nat) (fit : o + k ≤ 152) (other : o + k ≤ 72 ∨ 76 ≤ o) :
      Copy m heap (e + BitVec.ofNat 64 o) (e + BitVec.ofNat 64 o) k := by
    have part : Part (e + BitVec.ofNat 64 o, k) (e, 152) :=
      .at_ (s := (e, 152)) (BitVec.ofNat 64 o) k (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit)
    refine changes_copy stores (List.forall_mem_cons.mpr
      ⟨apart.mono_right part, List.forall_mem_singleton.mpr ?_⟩)
    rcases other with low | high
    · exact slice_apart (a := e) (o := o) (k := k) (q := 72) (j := 4) low (by decide)
    · exact (slice_apart (a := e) (o := 72) (k := 4) (q := o) (j := k) high (by omega)).symm
  have pos0 := read_copied (kept (posOff.mono_right (.head (by decide)))
    (posOff'.mono_right (.head (by decide)) : Apart (e, 152) (pos, 4)))
  have pos4 : readLE heap (pos + 4#64) 4 = readLE m (pos + 4#64) 4 := by
    have part : Part (pos + 4#64, 4) (pos, 8) := .at_ (s := (pos, 8)) 4#64 4
      (Nat.le_of_ble_eq_true rfl)
    exact read_copied (kept (posOff.mono_right part) (posOff'.mono_right part))
  have params' := (read_copied (kept paramsOff paramsOff')).trans value
  have height' := (read_copied (kept segOff segOff')).trans at_
  have x' := (read_copied (field 24 4 (by decide) (.inl (by decide)))).trans height
  have st' := (read_copied (field 88 4 (by decide) (.inr (by decide)))).trans status
  suffices go : ∀ u : Nat → Word, u 2 = r 2 - 400#64 → u 8 = pos → u 9 = e →
      u 21 = chainman → u 25 = cell → Keeps [3, 4, 18, 19, 20, 22, 23, 24, 26, 27] u r →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 204#64, u, heap⟩ post by
    have code' := code.chain .receivedBlock
    rv_run code'
    refine leads_branch (fun none => ?_) fun some => ?_
    · exact go _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    have correct := settled.resolve_left some
    have up' := (read_copied (field 8 8 (by decide) (.inl (by decide)))).trans up
    have count' := (read_copied (field 80 8 (by decide) (.inr (by decide)))).trans count
    have low (y : Word) : y <<< 32 >>> 32 = (y.setWidth 32).setWidth 64 := by bv_decide
    rv_run code'
    refine leads_branch (fun top => ?_) fun below => ?_
    · rw [countAt, ite_eq_left top, BitVec.add_zero] at correct
      rv_run code'
      refine leads_branch (fun _ => ?_) fun wrong => absurd (correct.trans (low _).symm) wrong
      exact go _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    · rw [countAt, ite_eq_right below, BitVec.add_comm] at correct
      have ⟨shown, value', clear, clear'⟩ := parent below
      have above := (read_copied (kept clear clear')).trans value'
      rv_run code'
      refine leads_branch (fun _ => ?_) fun wrong =>
        absurd (correct.trans (congrArg (T (prev e) + ·) (low _).symm)) wrong
      exact go _ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
  intro u u2 u8 u9 u21 u25 keeps
  have small : (st.setWidth 32).setWidth 64 = st := by rw [← status, clip_four]
  have done : ∀ (v : Nat → Word) (fin : Memory),
      Changes [(e + 28#64, 12), (e + 88#64, 4)] heap fin →
      readLE fin (e + 28#64) 4 = readLE m pos 4 →
      readLE fin (e + 32#64) 4 = readLE m (pos + 4#64) 4 → readLE fin (e + 36#64) 4 = 0#64 →
      readLE fin (e + 88#64) 4 =
        receivedStatus (decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt)) st →
      v 2 = r 2 - 400#64 → v 9 = e → v 21 = chainman → v 25 = cell →
      Keeps [3, 4, 18, 19, 20, 22, 23, 24, 26, 27] v r →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 260#64, v, fin⟩ post := by
    intro v fin later at28 at32 at36 at88 v2 v9 v21 v25 saved
    have part28 : Part (e + 28#64, 12) (e, 152) :=
      .at_ (s := (e, 152)) 28#64 12 (Nat.le_of_ble_eq_true rfl)
    have part88 : Part (e + 88#64, 4) (e, 152) :=
      .at_ (s := (e, 152)) 88#64 4 (Nat.le_of_ble_eq_true rfl)
    have still {a : Word} {n : Nat} (one : Apart (e + 28#64, 12) (a, n))
        (two : Apart (e + 88#64, 4) (a, n)) : readLE fin a n = readLE heap a n :=
      read_copied (changes_copy later
        (List.forall_mem_cons.mpr ⟨one, List.forall_mem_singleton.mpr two⟩))
    have slotKept (o : Nat) (fit : o + 8 ≤ 400) :
        readLE fin (r 2 - 400#64 + BitVec.ofNat 64 o) 8 =
          readLE heap (r 2 - 400#64 + BitVec.ofNat 64 o) 8 := by
      have part : Part (r 2 - 400#64 + BitVec.ofNat 64 o, 8) (r 2 - 400#64, 400) :=
        .at_ (s := (r 2 - 400#64, 400)) (BitVec.ofNat 64 o) 8 (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit)
      exact still ((apart.symm.mono part28).mono_right part)
        ((apart.symm.mono part88).mono_right part)
    have slot (o k : Nat) (fit : o + 8 ≤ 400) (same : k + o = 400) :
        readLE fin (r 2 - BitVec.ofNat 64 k) 8 = readLE heap (r 2 - BitVec.ofNat 64 k) 8 := by
      have place : r 2 - BitVec.ofNat 64 k = r 2 - 400#64 + BitVec.ofNat 64 o := by
        have : (400#64 : Word) = BitVec.ofNat 64 k + BitVec.ofNat 64 o := by
          rw [← BitVec.ofNat_add, same]
        rw [this]
        bv_omega
      rw [place]
      exact slotKept o fit
    have total' : readLE fin (e + 72#64) 4 =
        (((end_ - begin_).sshiftRight 4).setWidth 32).setWidth 64 :=
      (still (slice_apart (a := e) (o := 28) (k := 12) (q := 72) (j := 4) (by decide)
          (by decide)).symm
        (slice_apart (a := e) (o := 72) (k := 4) (q := 88) (j := 4) (by decide)
          (by decide))).trans total
    refine next v fin ?_ total' at28 at32 at36 at88 v2 v9 v21 v25 saved
      ((slot 24 376 (by decide) rfl).trans name) ((slot 296 104 (by decide) rfl).trans sg)
      ((slot 392 8 (by decide) rfl).trans s1) ((slot 384 16 (by decide) rfl).trans s8)
      ((slot 376 24 (by decide) rfl).trans s9) ((slot 368 32 (by decide) rfl).trans s18)
      ((slot 360 40 (by decide) rfl).trans s19) ((slot 352 48 (by decide) rfl).trans s20)
      ((slot 344 56 (by decide) rfl).trans s21) ((slot 336 64 (by decide) rfl).trans s22)
      ((slot 328 72 (by decide) rfl).trans s23) ((slot 320 80 (by decide) rfl).trans s24)
      ((slot 312 88 (by decide) rfl).trans s25) ((slot 304 96 (by decide) rfl).trans s26)
    refine (changes_parts (qs := [(r 2 - 400#64, 400), (e, 152)]) stores ?_).trans
      (changes_parts later ?_)
    · exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, Part.refl⟩,
        List.forall_mem_singleton.mpr ⟨(e, 152), List.mem_cons_of_mem _ List.mem_cons_self,
          .at_ (s := (e, 152)) 72#64 4 (Nat.le_of_ble_eq_true rfl)⟩⟩
    · exact List.forall_mem_cons.mpr
        ⟨⟨(e, 152), List.mem_cons_of_mem _ List.mem_cons_self, part28⟩,
          List.forall_mem_singleton.mpr
            ⟨(e, 152), List.mem_cons_of_mem _ List.mem_cons_self, part88⟩⟩
  have level : receivedStatus (decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt)) st =
      let y := st ||| if decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt)
        then 136#64 else 8#64
      if y &&& 96#64 = 0#64 ∧ (y &&& 7#64).toNat ≤ 2 then y &&& 4294967288#64 ||| 3#64 else y :=
    rfl
  suffices raise : ∀ (y : Word), y = (st.setWidth 32).signExtend 64 |||
      (if decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt) then 136#64 else 8#64) →
      ∀ (u' : Nat → Word) (heap' : Memory), Changes [(e + 28#64, 12), (e + 88#64, 4)] heap heap' →
      readLE heap' (e + 28#64) 4 = readLE m pos 4 →
      readLE heap' (e + 32#64) 4 = readLE m (pos + 4#64) 4 → readLE heap' (e + 36#64) 4 = 0#64 →
      readLE heap' (e + 88#64) 4 = (y.setWidth 32).setWidth 64 → u' 13 = y → u' 15 = y →
      u' 2 = r 2 - 400#64 → u' 9 = e → u' 21 = chainman → u' 25 = cell →
      Keeps [3, 4, 18, 19, 20, 22, 23, 24, 26, 27] u' r → ChainCode p heap' →
      Leads p lib ⟨if y &&& 96#64 = 0#64 then coreRV64ReceivedBlockBase + 252#64
        else coreRV64ReceivedBlockBase + 260#64, u', heap'⟩ post by
    have code' := code.chain .receivedBlock
    rv_run code'
    refine leads_branch (fun low => ?_) fun high => ?_
    · have no : decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt) = false :=
        decide_eq_false (by
          rw [BitVec.toInt_signExtend_of_le (by decide),
            BitVec.toInt_signExtend_of_le (by decide)] at low
          omega)
      rv_run code'
      refine leads_pause (known := fun heap' =>
        Changes [(e + 28#64, 12), (e + 88#64, 4)] heap heap' ∧
        readLE heap' (e + 28#64) 4 = readLE m pos 4 ∧
        readLE heap' (e + 32#64) 4 = readLE m (pos + 4#64) 4 ∧ readLE heap' (e + 36#64) 4 = 0#64 ∧
        readLE heap' (e + 88#64) 4 =
          ((((st.setWidth 32).signExtend 64 ||| 8#64).setWidth 32).setWidth 64) ∧
        ChainCode p heap')
        ⟨by region, by
            refine Eq.trans ?_ (low_signed m pos)
            rv_fact, by
            refine Eq.trans ?_ (low_signed m (pos + 4#64))
            rv_fact, by
            rv_fact
            decide, by
            refine Eq.trans (b := (((((st.setWidth 32).signExtend 64 ||| 8#64) >>> 0).setWidth
              32).setWidth 64)) (by rv_fact) (by rw [BitVec.ushiftRight_zero]),
          by assumption⟩ ?_
      intro heap' ⟨later, at28, at32, at36, at88, code⟩
      exact raise _ (by rw [no]; rfl) _ heap' later at28 at32 at36 at88 (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) code
    · have yes : decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt) = true :=
        decide_eq_true (by
          rw [BitVec.toInt_signExtend_of_le (by decide),
            BitVec.toInt_signExtend_of_le (by decide)] at high
          omega)
      rv_run code'
      refine leads_pause (known := fun heap' =>
        Changes [(e + 28#64, 12), (e + 88#64, 4)] heap heap' ∧
        readLE heap' (e + 28#64) 4 = readLE m pos 4 ∧
        readLE heap' (e + 32#64) 4 = readLE m (pos + 4#64) 4 ∧ readLE heap' (e + 36#64) 4 = 0#64 ∧
        readLE heap' (e + 88#64) 4 =
          ((((st.setWidth 32).signExtend 64 ||| 136#64).setWidth 32).setWidth 64) ∧
        ChainCode p heap')
        ⟨by region, by
            refine Eq.trans ?_ (low_signed m pos)
            rv_fact, by
            refine Eq.trans ?_ (low_signed m (pos + 4#64))
            rv_fact, by
            rv_fact
            decide, by
            refine Eq.trans (b := (((((st.setWidth 32).signExtend 64 ||| 136#64) >>> 0).setWidth
              32).setWidth 64)) (by rv_fact) (by rw [BitVec.ushiftRight_zero]),
          by assumption⟩ ?_
      intro heap' ⟨later, at28, at32, at36, at88, code⟩
      exact raise _ (by rw [yes]; rfl) _ heap' later at28 at32 at36 at88 (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) code
  intro y value' u' heap' later at28 at32 at36 at88 r13 r15 u2' u9' u21' u25' saved code
  have code' := code.chain .receivedBlock
  have bits (s : BitVec 32) (w : Bool) :
      let y := s.signExtend 64 ||| if w then 136#64 else 8#64
      let z := s.setWidth 64 ||| if w then 136#64 else 8#64
      y &&& 96#64 = z &&& 96#64 ∧ y &&& 7#64 = z &&& 7#64 ∧ (y.setWidth 32).setWidth 64 = z ∧
        ((y &&& 18446744073709551608#64 ||| 3#64).setWidth 32).setWidth 64 =
          z &&& 4294967288#64 ||| 3#64 := by
    cases w <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> bv_decide
  have ⟨flags, low3, kept', raised⟩ := bits (st.setWidth 32)
    (decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt))
  rw [small, ← value'] at flags low3 kept' raised
  rw [kept'] at at88
  refine leads_branch (fun clear => ?_) fun failed => ?_
  · rv_run code'
    refine leads_branch (fun below => ?_) fun above => ?_
    · rv_run code' 260
      refine leads_pause (known := fun fin => Changes [(e + 88#64, 4)] heap' fin ∧
          readLE fin (e + 88#64) 4 =
            (st ||| if decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt)
              then 136#64 else 8#64) &&& 4294967288#64 ||| 3#64)
        ⟨by region, by
          refine Eq.trans (b := ((((y &&& 18446744073709551608#64 ||| 3#64) >>> 0).setWidth
            32).setWidth 64)) (by rv_fact) (by rw [BitVec.ushiftRight_zero]; exact raised)⟩ ?_
      intro fin ⟨store, last⟩
      have other (o : Nat) (low : o + 4 ≤ 88) : readLE fin (e + BitVec.ofNat 64 o) 4 =
          readLE heap' (e + BitVec.ofNat 64 o) 4 :=
        read_copied (changes_copy store (List.forall_mem_singleton.mpr
          (slice_apart (a := e) (o := o) (k := 4) (q := 88) (j := 4) low (by decide))))
      have status' : receivedStatus
          (decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt)) st =
          (st ||| if decide ((seg.setWidth 32).toInt ≤ (x.setWidth 32).toInt)
            then 136#64 else 8#64) &&& 4294967288#64 ||| 3#64 := by
        rw [level]
        refine ite_eq_left ⟨flags.symm.trans clear, ?_⟩
        rw [← low3]
        exact below
      refine done _ fin (later.trans (store.mono fun _ mem =>
          List.mem_cons_of_mem _ mem)) ((other 28 (by decide)).trans at28)
        ((other 32 (by decide)).trans at32) ((other 36 (by decide)).trans at36)
        (last.trans status'.symm) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    · refine done _ heap' later at28 at32 at36 (at88.trans ?_) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_keeps)
      rw [level]
      exact (ite_eq_right fun both => by
        have := both.2
        rw [← low3] at this
        exact above this).symm
  · refine done _ heap' later at28 at32 at36 (at88.trans ?_) u2' u9' u21' u25' saved
    rw [level]
    exact (ite_eq_right fun both => failed (flags.trans both.1)).symm

end BtcLean.Impl.ISA.RV64.Chain
