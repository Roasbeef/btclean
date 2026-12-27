import BtcLean.Impl.ISA.RV64.Parse.TxSegwit

/-!
  # The witness stacks in Core's transaction reader on RV64

  Checked claims:
  * `txWitness`: the function reads a witness stack for each input, and it
    accepts only the flags 1 and at least one stack with an item.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b d o : Word}
  {size c c0 n most all : Nat} {ver : UInt32} {tail bs r1 r2 rest : List UInt8}
  {ins : CountedList TxIn} {outs : CountedList TxOut} {wits : List WitnessStack}
  {f : UInt8} {m start heap out : Memory} {r u : Nat → Word}

/-- The decoder refuses the bytes behind the flags. -/
theorem rest_other (zero : f ≠ 0) (no : f = 1 → decodeSegwit ver bs = none) :
    decodeRest ver (0x00 :: f :: bs) = none := by
  by_cases one : f = 1
  · subst one
    exact no rfl
  · exact rest_flag zero one

/-- The form with witnesses, if a stack has an item. -/
theorem segwit_some (first : Codec.decode bs = some (ins, r1))
    (second : Codec.decode r1 = some (outs, r2))
    (last : decodeElems (α := WitnessStack) ins.val.length r2 = some (wits, rest))
    (full : ∃ x, x ∈ (zipInputs ins wits).val ∧ x.witness.NonEmpty) :
    decodeRest ver (0x00 :: 0x01 :: bs) = (Codec.decode (α := UInt32) rest).map fun z =>
      (.segwit ver (zipInputs ins wits) outs z.1 full, z.2) := by
  change decodeSegwit ver bs = _
  rw [segwit_all first second last]
  cases Codec.decode (α := UInt32) rest with
  | none => rfl
  | some z =>
    change (if some : _ then _ else _) = _
    rw [dite_eq_left full]
    rfl

/-- The decoder refuses witness stacks without items. -/
theorem segwit_bare (first : Codec.decode bs = some (ins, r1))
    (second : Codec.decode r1 = some (outs, r2))
    (last : decodeElems (α := WitnessStack) ins.val.length r2 = some (wits, rest))
    (bare : ¬∃ x, x ∈ (zipInputs ins wits).val ∧ x.witness.NonEmpty) :
    decodeSegwit ver bs = none := by
  rw [segwit_all first second last]
  cases Codec.decode (α := UInt32) rest with
  | none => rfl
  | some z =>
    change (if some : _ then _ else _) = _
    rw [dite_eq_right bare]

/-- Everything but the lock time is in memory. -/
theorem WitnessAt.draft (s : WitnessAt p lib H cell kind v r m start a b d size c ins.val r2 n
      wits 0 rest heap) (mid : TxMid p lib H cell kind v r m a b size o ver c0 r2 start)
    (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (made : Made H (vectorLayout outputLayout) (Far H m d (104 * ins.val.length)) (r 2 - 152#64)
      outs.val start) (first : Codec.decode bs = some (ins, r1))
    (second : Codec.decode r1 = some (outs, r2)) (few : r2.length ≤ bs.length)
    (full : ∃ x, x ∈ (zipInputs ins wits).val ∧ x.witness.NonEmpty)
    (paid : c + 3 * rest.length ≤ most) (u2 : u 2 = r 2 - 368#64) (u22 : u 22 = r 10)
    (kept : Keeps [3, 4] u r) :
    TxDraft p lib H cell kind v r m a b size o ver most (0x00 :: 0x01 :: bs) c rest
      (List.zipWith SegwitInput.mk ins.val wits) outs.val
      (fun time => .segwit ver (zipInputs ins wits) outs time full) u heap := by
  have ⟨env, frame, feed, pair, since, later, block, done, _, progress, begin', last, _, _, low,
    high⟩ := s
  have ⟨_, _, _, _, _, object, arg, here, there, version⟩ := mid
  have count : (List.zipWith SegwitInput.mk ins.val wits).length = ins.val.length := by
    have := progress.count
    rw [List.length_zipWith]
    omega
  have took := progress.less
  have ends : readLE heap (r 2 - 176#64 + 8#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) := by
    rwa [show r 2 - 176#64 + 8#64 = r 2 - 168#64 by bv_omega]
  refine ⟨⟨env, frame, feed, pair, since, object.since later, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    fun time => fits_segwit full, paid, ?_, u2, u22, kept⟩
  · clear high
    rv_fact
  · clear high
    rv_fact
  · clear high
    rv_fact
  · clear low
    rv_fact
  · exact made_vector (by decide) begin' (by rw [count]; exact ends)
      (done.away fun _ own => .inl own) (by rw [count]; exact block.low)
      (by rw [count]; exact block.owned.toShown) (by rw [count]; exact block.taken)
      (by rw [count]; exact block.fresh)
  · have header : Copy start heap (r 2 - 152#64) (r 2 - 152#64) 24 := by
      have := copy_slice (o := 144) (k := 24) high (by decide)
      rwa [show r 2 - 296#64 + BitVec.ofNat 64 144 = r 2 - 152#64 by bv_omega] at this
    refine (made.since later ?_ (.copy header)).away fun _ own => .inl own
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun y hit => .inl (owns.stream.hit (r := (a, 32)) hit), fun y hit => .inr hit,
      fun y hit => .inl (owns.stack.hit (r := (r 2 - 4992#64, 4992)) hit)⟩
  · exact segwit_some first second progress.finish full
  · simp only [List.length_cons]
    omega

set_option maxRecDepth 65536 in
/-- The witness stacks and the checks of the flags. -/
theorem txWitness (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (whole : Room H m all) (enough : most + 100 + scriptRoom ≤ all) (nonzero : f ≠ 0) (t : State)
    (s : TxPair p lib H cell kind v r m a b size o ver most f bs t) :
    Leads p lib t (TxDrafted p lib H cell kind v r m a b size o ver most (0x00 :: f :: bs)) := by
  rcases s with ⟨ins, outs, r1, rest, c, d, first, second, few, paid, at_, u2, u22, kept, mid,
    opened, made, flag⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨rest_other nonzero fun _ => none, thrown⟩)
  obtain ⟨pc, u, heap⟩ := t
  dsimp only at at_ u2 u22 kept mid opened made flag
  subst at_
  have env := mid.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have stack := site.stack
  have low := mid.since.owned owns.stack
  have left : Room H heap (failRoom + 1) := whole.after mid.since (by unfold scriptRoom at enough; omega)
  have begin' := opened.first
  have last : readLE heap (r 2 - 168#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) := by
    have last : readLE heap (r 2 - 176#64 + 8#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) :=
      opened.last
    rv_fact
  have code' := code .readTx
  rv_run code'
  refine leads_branch (fun even => ?_) fun odd => ?_
  · refine (txUnknown env stack low left (by rv_fact)).mono fun t thrown => .inr ⟨?_, thrown⟩
    refine rest_other nonzero ?_
    rintro rfl
    exact absurd even (by decide)
  rv_run code'
  by_cases full : ins.val = []
  · rw [ite_eq_left (by rw [full]; simp)]
    refine (txEmpty env stack low left (by rv_fact)).mono fun t thrown => .inr ⟨?_, thrown⟩
    refine rest_other nonzero fun _ => segwit_bare (wits := []) (rest := rest) first second
      (by rw [full]; rfl) ?_
    rintro ⟨x, mem, _⟩
    simp [zipInputs] at mem
  rw [ite_eq_right (opened.full full)]
  rv_run code' 734
  refine leads_held (known := fun w out => (w 2 = r 2 - 368#64 ∧ w 15 = d ∧ w 22 = r 10 ∧
    Keeps [3, 4] w r) ∧ Changes [(r 2 - 368#64, 32), (r 2 - 312#64, 128)] heap out ∧
    readLE out (r 2 - 296#64) 8 = f.toBitVec.setWidth 64 ∧
    readLE out (r 2 - 312#64) 8 = 0#64 ∧ readLE out (r 2 - 304#64) 8 = 0#64 ∧
    ParseHost p lib H cell kind v out)
    ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by region, by rv_fact, by rv_fact,
      by rv_fact, env⟩
    fun w m1 ⟨⟨w2, w15, w22, kept⟩, stores, flag, offset, count, env⟩ => ?_
  have ⟨mid, step⟩ := mid.local site owns stores env
  have opened := opened.local owns step stores
  have made : Made H (vectorLayout outputLayout) (Far H m d (104 * ins.val.length)) (r 2 - 152#64)
      outs.val m1 := by
    refine made.since step ?_ (.copy (changes_copy (a := r 2 - 152#64) (n := 24) stores
      (by simpa using ⟨by region, by region⟩)))
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun y hit => .inl ((taken_part owns.stack (b := r 2 - 368#64) (k := 32)
        (by region)).hit (r := (r 2 - 368#64, 32)) hit),
      fun y hit => .inl ((taken_part owns.stack (b := r 2 - 312#64) (k := 128)
        (by region)).hit (r := (r 2 - 312#64, 128)) hit)⟩
  have last : readLE m1 (r 2 - 168#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) := by
    have last : readLE m1 (r 2 - 176#64 + 8#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) :=
      opened.last
    rv_fact
  obtain ⟨k, size'⟩ : ∃ k, ins.val.length = k + 1 :=
    ⟨ins.val.length - 1, by have := List.length_pos_iff.mpr full; omega⟩
  have s : WitnessAt p lib H cell kind v r m m1 a b d size c ins.val rest 0 [] (k + 1) rest m1 :=
    ⟨env, mid.frame, mid.feed, mid.pair, mid.since, Since.refl.less (Nat.zero_le _), opened.block,
      fun j lt => absurd lt (by simp), fun j lt _ => opened.rows j lt, size' ▸ .start,
      opened.first, last, offset, count, fun _ _ => rfl, fun _ _ => rfl⟩
  refine (witnessLoop (wits := []) site owns whole enough s paid w2 w15 w22 kept).bind fun t done => ?_
  rcases done with ⟨wits, r3, c', s', paid', at_, t2, t22, t14, t15, kept⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨rest_other nonzero fun _ => segwit_witness first second none, thrown⟩)
  obtain ⟨pc, u1, m2⟩ := t
  dsimp only at at_ s' t2 t22 t14 t15 kept
  subst at_
  refine (witnessSearch s' full t2 t22 t14 t15 kept).bind fun t done => ?_
  obtain ⟨pc, u2, m3⟩ := t
  obtain ⟨same, t2, t22, kept, ⟨some, at_⟩ | ⟨none, at_⟩⟩ := done <;>
    dsimp only at same t2 t22 kept at_ <;> subst same at_
  swap
  · refine (txEmpty s'.env stack (s'.since.owned owns.stack)
      (whole.after s'.since (by unfold scriptRoom at enough; omega)) t2).mono fun t thrown =>
      .inr ⟨rest_other nonzero fun _ => segwit_bare first second s'.progress.finish none, thrown⟩
  have flag : readLE m3 (r 2 - 296#64) 8 = f.toBitVec.setWidth 64 := by
    have high := s'.high
    rv_fact
  have env := s'.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have code' := code .readTx
  rv_run code'
  refine leads_branch (fun is => ?_) fun no => ?_
  · obtain rfl : f = 1 := by
      apply UInt8.toBitVec_inj.mp
      exact BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat is)
    exact .done (.inl ⟨c', r3, _, outs.val, _, rfl, s'.draft mid owns made first second few some
      paid' (by rv_fact) (by rv_fact) (by dsimp only; rv_keeps)⟩)
  · refine (txUnknown env stack (s'.since.owned owns.stack)
      (whole.after s'.since (by unfold scriptRoom at enough; omega)) (by rv_fact)).mono fun t thrown =>
      .inr ⟨?_, thrown⟩
    refine rest_other nonzero ?_
    rintro rfl
    exact absurd rfl no

end BtcLean.Impl.ISA.RV64.Parse
