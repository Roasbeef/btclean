import BtcLean.Impl.ISA.RV64.Parse.TxWitness
import BtcLean.Impl.ISA.X86.Parse.TxFail
import BtcLean.Impl.ISA.X86.Parse.TxSegwit
import BtcLean.Impl.ISA.X86.Parse.WitnessSearch

/-!
  # The witness stacks of a transaction on x86-64

  Behind nonzero flags and the two vectors the reader tests the flags, reads one
  witness stack for each input and looks for a stack with an item.

  Checked claims:
  * `txWitness`: the reader reaches the lock time with the transaction of the
    witness form, or throws if the decoder refuses the bytes.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part copy_slice changes_copy)
open BtcLean.Impl.ISA.RV64.Parse (Room OpenVector Made Far RowBlock made_vector inputLayout
  outputLayout vectorLayout fullLayout scriptRoom cost decodeRest fits_segwit rest_other
  segwit_some segwit_bare segwit_witness failRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b d q : Word}
  {size c c0 n most all : Nat} {ver : UInt32} {bs r2 rest : List UInt8}
  {ins : CountedList TxIn} {outs : CountedList TxOut} {wits : List WitnessStack}
  {f : UInt8} {m start heap out : Memory} {r u : Nat → Word} {g : Flags}

/-- Everything but the lock time is in memory. -/
theorem WitnessAt.draft (s : WitnessAt p lib H fs kind v l r m start a b d size c ins.val r2 n
      wits 0 rest heap) (mid : TxMid p lib H fs kind v l r m a b size q ver c0 r2 start)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (made : Made H (vectorLayout outputLayout) (Far H m d (104 * ins.val.length)) (r 4 - 96#64)
      outs.val start) (first : Codec.decode bs = some (ins, r1))
    (second : Codec.decode r1 = some (outs, r2)) (few : r2.length ≤ bs.length)
    (full : ∃ x, x ∈ (zipInputs ins wits).val ∧ x.witness.NonEmpty)
    (paid : c + 3 * rest.length ≤ most) (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    TxDraft p lib H fs kind v l r m a b size q ver most (0x00 :: 0x01 :: bs) c rest
      (List.zipWith SegwitInput.mk ins.val wits) outs.val
      (fun time => .segwit ver (zipInputs ins wits) outs time full) u heap := by
  have ⟨env, frame, feed, pair, since, later, block, done, _, progress, argument, begin', last, _,
    _, low, high⟩ := s
  have ⟨_, _, _, _, _, _, outPlace, inPlace, here, there, version⟩ := mid
  have count : (List.zipWith SegwitInput.mk ins.val wits).length = ins.val.length := by
    have := progress.count
    rw [List.length_zipWith]
    omega
  have took := progress.less
  have ends : readLE heap (r 4 - 120#64 + 8#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) := by
    rwa [show r 4 - 120#64 + 8#64 = r 4 - 112#64 by bv_omega]
  refine ⟨⟨env, frame, feed, pair, since, argument, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    fun time => fits_segwit full, paid, ?_, u4, df⟩
  · clear high
    x_fact
  · clear high
    x_fact
  · clear high
    x_fact
  · clear high
    x_fact
  · clear low
    x_fact
  · exact made_vector (by decide) begin' (by rw [count]; exact ends)
      (done.away fun _ own => .inl own) (by rw [count]; exact block.low)
      (by rw [count]; exact block.owned.toShown) (by rw [count]; exact block.taken)
      (by rw [count]; exact block.fresh)
  · have header : Copy start heap (r 4 - 96#64) (r 4 - 96#64) 24 := by
      have := copy_slice (o := 112) (k := 24) high (by decide)
      rwa [show r 4 - 208#64 + BitVec.ofNat 64 112 = r 4 - 96#64 by bv_omega] at this
    refine (made.since later ?_ (.copy header)).away fun _ own => .inl own
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun y hit => .inl (owns.stream.hit (r := (a, 32)) hit), fun y hit => .inr hit,
      fun y hit => .inl ((taken_part owns.stack (b := r 4 - 4824#64) (k := 4832) (by region)).hit
        (r := (r 4 - 4824#64, 4832)) hit)⟩
  · exact segwit_some first second progress.finish full
  · simp only [List.length_cons]
    omega

set_option maxRecDepth 65536 in
/-- The witness stacks and the checks of the flags. -/
theorem txWitness (site : TxSite p r l a b size)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (whole : Room H m all) (enough : most + 100 + scriptRoom ≤ all) (nonzero : f ≠ 0) (t : State)
    (s : TxPair p lib H fs kind v l r m a b size q ver most f bs t) :
    Leads p lib t (TxDrafted p lib H fs kind v l r m a b size q ver most (0x00 :: f :: bs)) := by
  rcases s with ⟨ins, outs, r1, rest, c, d, first, second, few, paid, at_, tls, u4, df, mid,
    opened, made, flag⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨rest_other nonzero fun _ => none, thrown⟩)
  obtain ⟨pc, u, g, heap, fs'⟩ := t
  dsimp only at at_ tls u4 df mid opened made flag
  subst at_ tls
  have env := mid.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have stack := site.stack
  have low := mid.since.owned owns.stack
  have part : Part (r 4 - 4824#64, 4832) (r 4 - 4920#64, 4928) := by region
  have left : Room H heap (failRoom + 1) :=
    whole.after mid.since (by unfold scriptRoom at enough; omega)
  have begin' := opened.first
  have last : readLE heap (r 4 - 112#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) := by
    have last : readLE heap (r 4 - 120#64 + 8#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) :=
      opened.last
    rwa [show r 4 - 120#64 + 8#64 = r 4 - 112#64 by bv_omega] at last
  have code' := code .readTx
  x_run code'
  refine leads_branch (fun even => ?_) fun odd => ?_
  · refine (txUnknown env stack (taken_part low part) left u4 df).mono fun t thrown =>
      .inr ⟨?_, thrown⟩
    refine rest_other nonzero ?_
    rintro rfl
    exact absurd even (by decide)
  x_run code'
  by_cases full : ins.val = []
  · rw [ite_eq_left (by rw [full]; simp)]
    refine (txEmpty env stack (taken_part low part) left (by x_fact)
      (by x_fact)).mono fun t thrown => .inr ⟨?_, thrown⟩
    refine rest_other nonzero fun _ => segwit_bare (wits := []) (rest := rest) first second
      (by rw [full]; rfl) ?_
    rintro ⟨x, mem, _⟩
    simp [zipInputs] at mem
  rw [ite_eq_right (opened.full full)]
  x_run code' 1102
  refine leads_pause (known := fun out => Changes [(r 4 - 224#64, 16)] heap out ∧
    readLE out (r 4 - 224#64) 8 = 0#64 ∧ readLE out (r 4 - 216#64) 8 = 0#64 ∧
    ParseHost p lib H fs' kind v out) ⟨by region, by x_fact, by x_fact, env⟩
    fun m1 ⟨stores, offset, count, env1⟩ => ?_
  have ⟨link, _, _, one, two, three, four, _, _, _, eight⟩ := site
  have inner : Part (r 4 - 224#64, 16) (r 4 - 4920#64, 4928) := by region
  have step := Since.changes (H := H) stores (by simpa using taken_part low inner)
  have mid1 : TxMid p lib H fs' kind v l r m a b size q ver c rest m1 := by
    simpa using mid.next site owns step env1
      (mid.feed.since step (by simpa using one.mono inner) (by simpa using two.mono inner))
      (by simpa [Covered] using .inr (by region))
      (by simpa using by region) (by simpa using by region) (by simpa using by region)
      (by simpa using by region)
  have own : ∀ q ∈ [(r 4 - 224#64, 16)], ∀ y, Hits q y → H.taken m y := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact fun y hit => (taken_part owns.stack (b := r 4 - 224#64) (k := 16) (by region)).hit
      (r := (r 4 - 224#64, 16)) hit
  have opened1 := opened.since step
    (changes_copy (a := r 4 - 120#64) (n := 24) stores (by simpa using by region)) own
  have made1 := made.since step (by
      simp only [List.nil_append]
      exact fun q mem y hit => .inl (own q mem y hit))
    (.copy (changes_copy (a := r 4 - 96#64) (n := 24) stores (by simpa using by region)))
  have flag1 : readLE m1 (r 4 - 201#64) 1 = f.toBitVec.setWidth 64 := by
    have flags := changes_copy (a := r 4 - 201#64) (n := 1) stores (by simpa using by region)
    x_fact
  have last1 : readLE m1 (r 4 - 112#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) := by
    have last : readLE m1 (r 4 - 120#64 + 8#64) 8 =
        d + BitVec.ofNat 64 (104 * ins.val.length) := opened1.last
    rwa [show r 4 - 120#64 + 8#64 = r 4 - 112#64 by bv_omega] at last
  obtain ⟨k, size'⟩ : ∃ k, ins.val.length = k + 1 :=
    ⟨ins.val.length - 1, by have := List.length_pos_iff.mpr full; omega⟩
  have s : WitnessAt p lib H fs' kind v l r m m1 a b d size c ins.val rest 0 [] (k + 1) rest m1 :=
    ⟨env1, mid1.frame, mid1.feed, mid1.pair, mid1.since, Since.refl.less (Nat.zero_le _),
      opened1.block, fun j lt => absurd lt (by simp), fun j lt _ => opened1.rows j lt,
      size' ▸ .start, mid1.argument, opened1.first, last1, offset, count, fun _ _ => rfl,
      fun _ _ => rfl⟩
  have ⟨o1, o2, o3, o4, o5⟩ := owns
  have used : ReaderOwns H r a b (r 6) size 4824 4832 16 m :=
    ⟨taken_part o1 (by region), o2, o3, o4, o5⟩
  refine (witnessLoop (wits := []) site used whole enough s paid (by x_fact) (by x_fact)
    (by x_fact)).bind fun t done => ?_
  rcases done with ⟨wits, r3, c', s', paid', at_, tls, t4, forward, t0, t2⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨rest_other nonzero fun _ => segwit_witness first second none, thrown⟩)
  obtain ⟨pc, u1, g1, m2, fs2⟩ := t
  dsimp only at at_ s' tls t4 forward t0 t2
  subst at_ tls
  refine (witnessSearch s' full t0 t2 t4 forward).bind fun t done => ?_
  obtain ⟨pc, u2, g2, m3, fs3⟩ := t
  obtain ⟨same, tls, t4, forward, ⟨some, at_⟩ | ⟨none, at_⟩⟩ := done <;>
    dsimp only at same tls t4 forward at_ <;> subst same at_ tls
  swap
  · refine (txEmpty s'.env stack (s'.since.owned used.stack)
      (whole.after s'.since (by unfold scriptRoom at enough; omega)) t4 forward).mono
      fun t thrown =>
      .inr ⟨rest_other nonzero fun _ => segwit_bare first second s'.progress.finish none, thrown⟩
  have flag2 : readLE m3 (r 4 - 201#64) 1 = f.toBitVec.setWidth 64 := by
    have high := s'.high
    x_fact
  have env := s'.env
  have code' := env.code .readTx
  x_run code'
  refine leads_branch (fun is => ?_) fun no => ?_
  · obtain rfl : f = 1 := by
      apply UInt8.toBitVec_inj.mp
      simpa using is
    exact .done (.inl ⟨c', r3, _, outs.val, _, rfl, rfl, s'.draft mid1 owns made1 first second few
      some paid' (by x_fact) (by x_fact)⟩)
  · refine (txUnknown env stack (s'.since.owned used.stack)
      (whole.after s'.since (by unfold scriptRoom at enough; omega)) (by x_fact) (by x_fact)).mono
      fun t thrown => .inr ⟨?_, thrown⟩
    refine rest_other nonzero ?_
    rintro rfl
    exact absurd rfl no

end BtcLean.Impl.ISA.X86.Parse
