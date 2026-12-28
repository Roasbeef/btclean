import BtcLean.Impl.ISA.RV64.Chain.Received.Counted
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedDirty
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedFields
import BtcLean.Impl.ISA.RV64.Chain.Received.Retree
import BtcLean.Impl.ISA.RV64.Chain.SinceAlso

/-!
  # The start of `ReceivedBlockTransactions` of Core on RV64

  The function fills the fields of the block index entry and adds the entry to the set of changed
  entries. Then it looks at the previous block.

  Checked claims:
  * `leads_receivedStart`: the run from the entry of the function to that point. It gives the new
    state of the chain selection and the saved registers on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)}
  {cell block e pos begin_ end_ par seg : Word} {K : ChainPlace} {V : ChainView} {r : Nat → Word}
  {m : Memory} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- `ReceivedBlockTransactions` writes the number of transactions, the position of the block and
the new status into the entry, and it adds the entry to the set of changed entries. -/
theorem leads_receivedStart (cover : TipCover p lib H) (host : Host p lib cell m)
    (code : ChainCode p m) (manager : K.manager = K.chainman + 2048#64)
    (stack : Owned p.readable p.writable 16 (r 2 - 4672#64, 4672))
    (taken : H.Owned m (r 2 - 4672#64) 4672)
    (here : SelectionAt p H (r 2 - 4672#64, 4672) K V m)
    (r10 : r 10 = K.chainman) (r11 : r 11 = block) (r12 : r 12 = e) (r13 : r 13 = pos)
    (vtx : Shown p.readable 8 (block + 80#64, 16))
    (first : readLE m (block + 80#64) 8 = begin_) (last : readLE m (block + 88#64) 8 = end_)
    (place : Shown p.readable 4 (pos, 8)) (entry : Owned p.readable p.writable 8 (e, 152))
    (known : e ∈ K.known) (other : e ∉ V.tips.list.map V.key)
    (posOff : Apart (r 2 - 4672#64, 4672) (pos, 8)) (posOff' : Apart (e, 152) (pos, 8))
    (parent : K.tree.prev e ≠ 0#64 → K.tree.prev e ∈ K.known ∧ K.tree.prev e ≠ e)
    (settled : K.tree.txs e = 0#64 ∨
      K.tree.txs e = countAt (fun _ => ((end_ - begin_).sshiftRight 4).setWidth 32
        |>.setWidth 64) K.tree.prev K.tree.txs e)
    (params : Shown p.readable 8 (K.chainman + 1832#64, 8))
    (value : readLE m (K.chainman + 1832#64) 8 = par)
    (paramsOff : Apart (r 2 - 4672#64, 4672) (K.chainman + 1832#64, 8))
    (paramsOff' : Apart (e, 152) (K.chainman + 1832#64, 8))
    (segwit : Shown p.readable 4 (par + 136#64, 4)) (at_ : readLE m (par + 136#64) 4 = seg)
    (segOff : Apart (r 2 - 4672#64, 4672) (par + 136#64, 4))
    (segOff' : Apart (e, 152) (par + 136#64, 4)) (room : ∃ k, H.room m (k + 1))
    (next : ∀ (v : Nat → Word) (fin : Memory) (D : Shape) (key' : Word → Word) (c : Nat),
      D = V.changed ∧ key' = V.changedKey ∧ c = 0 ∨
        Extended H m V.changed V.changedKey e D key' ∧ c = 1 →
      e ∈ D.list.map key' →
      SelectionAt p H (r 2 - 4672#64, 4672) K { V with
        status := Function.update V.status e
          (receivedStatus (decide ((seg.setWidth 32).toInt ≤ ((K.tree.height e).setWidth 32).toInt))
            (V.status e))
        changed := D, changedKey := key' } fin →
      readLE fin (e + 72#64) 4 = (((end_ - begin_).sshiftRight 4).setWidth 32).setWidth 64 →
      readLE fin (e + 28#64) 4 = readLE m pos 4 →
      readLE fin (e + 32#64) 4 = readLE m (pos + 4#64) 4 → readLE fin (e + 36#64) 4 = 0#64 →
      Since H [] ((r 2 - 4672#64, 4672) :: (e, 152) ::
        setParts (K.manager + 128#64) V.changed.list) 1 m fin → Frozen p m fin →
      v 2 = r 2 - 400#64 → v 9 = e → v 21 = K.chainman → v 25 = cell →
      Keeps [3, 4, 27] v r →
      readLE fin (r 2 - 104#64) 8 = readLE m cell 8 → readLE fin (r 2 - 8#64) 8 = r 1 →
      readLE fin (r 2 - 16#64) 8 = r 8 → readLE fin (r 2 - 24#64) 8 = r 9 →
      readLE fin (r 2 - 32#64) 8 = r 18 → readLE fin (r 2 - 40#64) 8 = r 19 →
      readLE fin (r 2 - 48#64) 8 = r 20 → readLE fin (r 2 - 56#64) 8 = r 21 →
      readLE fin (r 2 - 64#64) 8 = r 22 → readLE fin (r 2 - 72#64) 8 = r 23 →
      readLE fin (r 2 - 80#64) 8 = r 24 → readLE fin (r 2 - 88#64) 8 = r 25 →
      readLE fin (r 2 - 96#64) 8 = r 26 →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 340#64, v, fin⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase, r, m⟩ post := by
  have frame : Owned p.readable p.writable 16 (r 2 - 400#64, 400) := by region
  have framed : Part (r 2 - 400#64, 400) (r 2 - 4672#64, 4672) := by region
  obtain ⟨_, _, _, _, _, s6⟩ := here.below
  have entryOff : Apart (r 2 - 4672#64, 4672) (e, 152) := s6 e known
  have old := here.entries e known
  have up : Part (K.tree.prev e + 80#64, 8) (K.tree.prev e, 152) :=
    .at_ (s := (K.tree.prev e, 152)) 80#64 8 (Nat.le_of_ble_eq_true rfl)
  have above (some : K.tree.prev e ≠ 0#64) :
      Shown p.readable 8 (K.tree.prev e + 80#64, 8) ∧
        readLE m (K.tree.prev e + 80#64) 8 = K.tree.txs (K.tree.prev e) ∧
          Apart (r 2 - 400#64, 400) (K.tree.prev e + 80#64, 8) ∧
            Apart (e, 152) (K.tree.prev e + 80#64, 8) := by
    have ⟨mem, ne⟩ := parent some
    have before := here.entries _ mem
    have pair : Apart (e, 152) (K.tree.prev e, 152) := by
      have turns : Std.Symm fun a b : Word => Apart (a, 152) (b, 152) := ⟨fun _ _ gap => gap.symm⟩
      exact here.beside.2.2.2.2.2.forall known mem ne.symm
    have shown := before.shown
    refine ⟨by region, before.txs, ((s6 _ mem).mono framed).mono_right up, pair.mono_right up⟩
  refine leads_receivedFields (T := K.tree.txs) (prev := K.tree.prev) (chainman := K.chainman)
    (block := block) (e := e) (pos := pos) (begin_ := begin_) (end_ := end_) (par := par)
    (seg := seg) (x := K.tree.height e) (st := V.status e) host code frame r10 r11 r12 r13 vtx
    first last place entry (entryOff.mono framed) (posOff.mono framed) posOff' old.prev above
    old.txs settled params value (paramsOff.mono framed) paramsOff' segwit at_ (segOff.mono framed)
    segOff' old.height old.status fun u heap stores total at28 at32 at36 at88 u2 u9 u21 u25 keeps
    name canary s1 s8 s9 s18 s19 s20 s21 s22 s23 s24 s25 s26 => ?_
  obtain ⟨mid, onStack, onEntry, _⟩ := Changes.split (rs := [(r 2 - 400#64, 400)])
    (ss := [(e + 28#64, 12), (e + 72#64, 4), (e + 88#64, 4)]) stores
  have framedOwn : H.Owned m (r 2 - 400#64) 400 := used_part taken framed
  have one : Since H [] [(r 2 - 400#64, 400)] 0 m mid :=
    .changes onStack (List.forall_mem_singleton.mpr framedOwn)
  have here1 := here.quiet one (List.forall_mem_singleton.mpr framed)
  have inEntry : ∀ q ∈ [(e + 28#64, 12), (e + 72#64, 4), (e + 88#64, 4)], Part q (e, 152) :=
    List.forall_mem_cons.mpr ⟨.at_ (s := (e, 152)) 28#64 12 (Nat.le_of_ble_eq_true rfl),
      List.forall_mem_cons.mpr ⟨.at_ (s := (e, 152)) 72#64 4 (Nat.le_of_ble_eq_true rfl),
        List.forall_mem_singleton.mpr
          (.at_ (s := (e, 152)) 88#64 4 (Nat.le_of_ble_eq_true rfl))⟩⟩
  have whole : Changes [(e, 152)] mid heap := changes_parts onEntry fun q mem =>
    ⟨(e, 152), .head _, inEntry q mem⟩
  have mine := here1.used (e, 152) (by simp [selectionParts, known])
  have two : Since H [] [(e, 152)] 0 mid heap :=
    .changes whole (List.forall_mem_singleton.mpr mine)
  have prior := here1.entries e known
  have field (o k : Nat) (low : o + k ≤ 28 ∨ 40 ≤ o) (high : o + k ≤ 72 ∨ 76 ≤ o)
      (top : o + k ≤ 88 ∨ 92 ≤ o) (fit : o + k ≤ 152) :
      Copy mid heap (e + BitVec.ofNat 64 o) (e + BitVec.ofNat 64 o) k := by
    refine changes_copy onEntry (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr
      ⟨?_, List.forall_mem_singleton.mpr ?_⟩⟩)
    · rcases low with low | low
      · exact slice_apart (a := e) (o := o) (k := k) (q := 28) (j := 12) low (by omega)
      · exact (slice_apart (a := e) (o := 28) (k := 12) (q := o) (j := k) low (by omega)).symm
    · rcases high with high | high
      · exact slice_apart (a := e) (o := o) (k := k) (q := 72) (j := 4) high (by omega)
      · exact (slice_apart (a := e) (o := 72) (k := 4) (q := o) (j := k) high (by omega)).symm
    · rcases top with top | top
      · exact slice_apart (a := e) (o := o) (k := k) (q := 88) (j := 4) top (by omega)
      · exact (slice_apart (a := e) (o := 88) (k := 4) (q := o) (j := k) top (by omega)).symm
  have entry' : TreeEntryAt p K.tree (receivedStatus
      (decide ((seg.setWidth 32).toInt ≤ ((K.tree.height e).setWidth 32).toInt)) (V.status e))
      e heap := by
    refine
      { shown := prior.shown
        own := prior.own
        prev := (read_copied (field 8 8 (by decide) (by decide) (by decide) (by decide))).trans
          prior.prev
        height := (read_copied (field 24 4 (by decide) (by decide) (by decide) (by decide))).trans
          prior.height
        txs := (read_copied (field 80 8 (by decide) (by decide) (by decide) (by decide))).trans
          prior.txs
        status := at88
        rank := prior.rank.copied
          (field 40 32 (by decide) (by decide) (by decide) (by decide))
          (field 140 4 (by decide) (by decide) (by decide) (by decide)) }
  have here2 := here1.retree (e := e) (E := K.tree) known other rfl rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) whole entry'
  have status' : (fun a => if a = e then receivedStatus
      (decide ((seg.setWidth 32).toInt ≤ ((K.tree.height e).setWidth 32).toInt)) (V.status e)
      else V.status a) = Function.update V.status e (receivedStatus
      (decide ((seg.setWidth 32).toInt ≤ ((K.tree.height e).setWidth 32).toInt)) (V.status e)) := by
    funext a
    rw [Function.update_apply]
  rw [status'] at here2
  have both : Since H [] [(r 2 - 400#64, 400), (e, 152)] 0 m heap := by
    have first := one.parts (T := [(r 2 - 400#64, 400), (e, 152)])
      (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)
    exact first.trans two (by simp) (List.forall_mem_singleton.mpr
      (.inl ⟨_, .tail _ (.head _), .refl⟩))
  have same : Frozen p m heap := by
    have coarse : Changes [(r 2 - 400#64, 400), (e, 152)] m heap :=
      changes_parts stores (List.forall_mem_cons.mpr ⟨⟨_, .head _, .refl⟩, fun q mem =>
        ⟨(e, 152), .tail _ (.head _), inEntry q mem⟩⟩)
    exact changes_frozen coarse (List.forall_mem_cons.mpr
      ⟨frame.write, List.forall_mem_singleton.mpr entry.write⟩)
  have base : u 2 = r 2 - 400#64 := u2
  have low : Part (u 2 - 4160#64, 4560) (r 2 - 4672#64, 4672) := by
    rw [base]
    region
  have set : PointersAt p H (K.chainman + 2176#64) V.changed V.changedKey heap := by
    have := here2.changed
    rwa [manager, BitVec.add_assoc] at this
  have parts : setParts (K.manager + 128#64) V.changed.list =
      setParts (K.chainman + 2176#64) V.changed.list := by
    rw [manager, BitVec.add_assoc]
    rfl
  refine leads_receivedDirty (e := e) (chainman := K.chainman) (t := V.changed)
    (key := V.changedKey) cover (host.frozen same) (code.frozen same)
    (by rw [base]; region) (used_part (both.owned taken) low) set
    (fun q mem => (here2.below.2.2.2.2.1 q (parts ▸ mem)).mono low)
    (room.imp fun k all => both.room _ all) (by
      have : u 2 + 24#64 = r 2 - 376#64 := by
        rw [base]
        bv_omega
      rw [this]
      exact name) u9 u21 u25
    fun v fin D key' c kind changed found step frozen front back saved => ?_
  rw [← parts] at step
  have stepParts : ∀ q ∈ (u 2 - 4160#64, 4320) :: setParts (K.manager + 128#64) V.changed.list,
      Part q (r 2 - 4672#64, 4672) ∨ q ∈ setParts (K.manager + 128#64) V.changed.list := by
    refine List.forall_mem_cons.mpr ⟨.inl ?_, fun q mem => .inr mem⟩
    rw [base]
    region
  obtain ⟨_, _, s3, s4, s5, s6'⟩ := here2.below
  obtain ⟨_, b2, _, b4, b5, _⟩ := here2.beside
  have off {a : Word} {n : Nat} (stacked : Apart (r 2 - 4672#64, 4672) (a, n))
      (dirty : ∀ q ∈ setParts (K.manager + 128#64) V.changed.list, Apart q (a, n)) :
      ∀ q ∈ (u 2 - 4160#64, 4320) :: setParts (K.manager + 128#64) V.changed.list,
        Apart q (a, n) := fun q mem =>
    (stepParts q mem).elim (fun part => stacked.mono part) (dirty q)
  have status88 : ∀ a : Word, Part (a + 88#64, 4) (a, 152) := fun a =>
    .at_ (s := (a, 152)) 88#64 4 (Nat.le_of_ble_eq_true rfl)
  have after : SelectionAt p H (r 2 - 4672#64, 4672) K { V with
      status := Function.update V.status e (receivedStatus
        (decide ((seg.setWidth 32).toInt ≤ ((K.tree.height e).setWidth 32).toInt)) (V.status e))
      changed := D, changedKey := key' } fin := by
    refine here2.step (T := V.tips) (D := D) (key := key')
      (best := V.worst) step (fun q mem => ?_) (by simp)
      (here2.tips.since step fun q mem r inside => ?_) (.refl _) ?_
      (by rw [manager, BitVec.add_assoc]; exact changed) (fun y mem => ?_) (fun a mem => ?_) ?_
      here2.worstAt
    · rcases stepParts q mem with part | inside
      · exact ⟨_, .head _, part⟩
      · refine ⟨q, ?_, .refl⟩
        simp only [movingParts, List.mem_cons, List.mem_append]
        exact .inr (.inr (.inr (.inl inside)))
    · exact off (s4 r inside) (fun a mine => ((b4 r inside).1 a mine).symm) q mem
    · have place : K.state + 192#64 = K.state + 160#64 + 32#64 := by bv_omega
      have part : Part (K.state + 160#64 + 32#64, 8) (K.state + 160#64, 40) :=
        .at_ (s := (K.state + 160#64, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)
      have := step.copy (used_part here2.tips.taken part)
        (off ((s4 _ (.head _)).mono_right part) fun q mine =>
          (((b4 _ (.head _)).1 q mine).symm).mono_right part)
      have old := here2.count
      rw [place] at old ⊢
      exact (read_copied this).trans old
    · rcases kind with ⟨rfl, _, _⟩ | ⟨⟨_, a, perm, new⟩, _⟩
      · exact .inl mem
      rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | mem
      · exact .inr new
      · exact .inl mem
    · have := step.copy (used_part (here2.used (a, 152) (by simp [selectionParts, mem]))
          (status88 a))
        (off ((s6' a mem).mono_right (status88 a)) fun q mine =>
          (b5 q mine a mem).mono_right (status88 a))
      have old := (here2.entries a mem).status
      rv_fact
    · have : Copy heap fin (K.chainman + 24#64) (K.chainman + 24#64) 8 :=
        step.copy (here2.used (K.chainman + 24#64, 8) (by simp [selectionParts]))
          (off s3 fun q mine => (b2 q mine).symm)
      have old := here2.worst
      rv_fact
  have v2 : v 2 = r 2 - 400#64 := (saved 2 (by decide)).trans base
  have framedKept : Copy heap fin (r 2 - 400#64 + 160#64) (r 2 - 400#64 + 160#64) 240 := by
    rwa [base] at back
  have keptEntry (o k : Nat) (fit : o + k ≤ 152) :
      readLE fin (e + BitVec.ofNat 64 o) k = readLE heap (e + BitVec.ofNat 64 o) k := by
    have part : Part (e + BitVec.ofNat 64 o, k) (e, 152) :=
      .at_ (s := (e, 152)) (BitVec.ofNat 64 o) k (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact fit)
    exact read_copied (step.copy (used_part (here2.used (e, 152) (by simp [selectionParts, known]))
      part) (off ((s6' e known).mono_right part) fun q mine =>
        (b5 q mine e known).mono_right part))
  have slot (o k : Nat) (fit : o + 8 ≤ 240) (same : k + (160 + o) = 400) :
      readLE fin (r 2 - BitVec.ofNat 64 k) 8 = readLE heap (r 2 - BitVec.ofNat 64 k) 8 := by
    have place : r 2 - BitVec.ofNat 64 k = r 2 - 400#64 + 160#64 + BitVec.ofNat 64 o := by
      have : (400#64 : Word) = BitVec.ofNat 64 k + (160#64 + BitVec.ofNat 64 o) := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, same]
      rw [this]
      bv_omega
    rw [place]
    exact read_copied (copy_slice (o := o) (k := 8) framedKept fit)
  have all : Since H [] ((r 2 - 4672#64, 4672) :: (e, 152) ::
      setParts (K.manager + 128#64) V.changed.list) 1 m fin := by
    have first := both.parts (T := (r 2 - 4672#64, 4672) :: (e, 152) ::
      setParts (K.manager + 128#64) V.changed.list) (List.forall_mem_cons.mpr
        ⟨⟨_, .head _, framed⟩, List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩)
    refine (first.trans step (by simp) fun q mem => .inl ?_).less
      (by rcases kind with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> omega)
    rcases stepParts q mem with part | inside
    · exact ⟨_, .head _, part⟩
    · exact ⟨q, .tail _ (.tail _ inside), .refl⟩
  have more : Extended H heap V.changed V.changedKey e D key' →
      Extended H m V.changed V.changedKey e D key' := fun more => more.since both
  refine next v fin D key' c (kind.imp_right fun ⟨grown, one⟩ => ⟨more grown, one⟩) found after
    ?_ ?_ ?_ ?_ all (same.trans frozen) v2 ((saved 9 (by decide)).trans u9)
    ((saved 21 (by decide)).trans u21) ((saved 25 (by decide)).trans u25)
    (fun i no => ?_) ((slot 136 104 (by decide) rfl).trans canary)
    ((slot 232 8 (by decide) rfl).trans s1) ((slot 224 16 (by decide) rfl).trans s8)
    ((slot 216 24 (by decide) rfl).trans s9) ((slot 208 32 (by decide) rfl).trans s18)
    ((slot 200 40 (by decide) rfl).trans s19) ((slot 192 48 (by decide) rfl).trans s20)
    ((slot 184 56 (by decide) rfl).trans s21) ((slot 176 64 (by decide) rfl).trans s22)
    ((slot 168 72 (by decide) rfl).trans s23) ((slot 160 80 (by decide) rfl).trans s24)
    ((slot 152 88 (by decide) rfl).trans s25) ((slot 144 96 (by decide) rfl).trans s26)
  · exact (keptEntry 72 4 (by decide)).trans total
  · exact (keptEntry 28 4 (by decide)).trans at28
  · exact (keptEntry 32 4 (by decide)).trans at32
  · exact (keptEntry 36 4 (by decide)).trans at36
  · have few : i ∈ [2, 3, 4, 9, 20, 21, 22, 23, 24, 25, 26, 27] ∧
        i ∈ [3, 4, 18, 19, 20, 22, 23, 24, 26, 27] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at no ⊢
      omega
    exact (saved i few.1).trans (keeps i few.2)

end BtcLean.Impl.ISA.RV64.Chain
