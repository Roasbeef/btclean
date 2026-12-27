import BtcLean.Impl.ISA.X86.Parse.ComputeHash
import BtcLean.Impl.ISA.X86.Parse.HeadVersion

/-!
  # The merkle root and the time of a block on x86-64

  Checked claims:
  * `headRoot`: the function copies the merkle root from the stream to the block,
    or it throws.
  * `headTime`: the same for the time.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since Spells add_sub_cancel_word copy_trans
  taken_part)
open BtcLean.Impl.ISA.RV64.Parse (PairAt Room StreamAt failRoom streamLimit takeBytes takeBytes_some
  takeBytes_none word_add copy_field StreamBlock.advance)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b : Word}
  {size k : Nat} {bs : List UInt8} {m heap : Memory} {r u : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
/-- The merkle root. -/
theorem headRoot (site : BlockSite p r l a b size) (owns : BlockOwns H r a b size m)
    (room : Room H m (failRoom + 1)) (t : State)
    (s : HeadStep p lib H fs kind v l r m a b size bs 36 120#64 t) :
    Leads p lib t (HeadStep p lib H fs kind v l r m a b size bs 68 203#64) := by
  rcases s with ⟨s, at_, fsAt, regs⟩ | wrong
  swap
  · exact .done (.inr wrong)
  obtain ⟨pc, u, g, heap, fsNow⟩ := t
  dsimp only at s at_ fsAt regs
  subst at_ fsNow
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨u4, u3, u5, u12, df, kept⟩ := regs
  have ⟨⟨streamOwned, data, off, limit⟩, streamTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := s.feed
  change Owned (reads p) (writes p) 8 (a, 32) at streamOwned
  change Shown (reads p) 1 (b, size) at data
  unfold streamLimit at limit
  have enough := s.enough
  rw [List.length_drop] at fit slast
  have stackIn := s.since.owned owns.stack
  have room := room.still s.since
  have code' := code .readBlock
  x_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun no => by omega) fun _ => ?_
  x_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun long => ?_
  · x_fail .readBlockThrow using code fail from stackIn, room
    exact .inr ⟨by omega, thrown⟩
  x_run code' 177
  refine leads_pause (known := fun out => Changes [(r 6 + 36#64, 32)] heap out ∧
    Copy heap out (r 6 + 36#64) (b + BitVec.ofNat 64 pos) 32 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by
      refine copy_eight (copy_eight (copy_eight (copy_eight copy_zero ?_) ?_) ?_) ?_
        <;> x_fact, env⟩
    fun m1 ⟨stores, same32, env⟩ => ?_
  have step := Since.changes (H := H) stores (by
    simpa using taken_part (s.since.owned owns.object) (b := r 6 + 36#64) (k := 32) (by region))
  have text : Spells (r 6 + 36#64) ((bs.drop 36).take 32) m1 :=
    (spells.take 32).moved same32 (by simp)
  have finish {w : Nat → Word} {g : Flags} {out : Memory} {j : Nat}
      (env : ParseHost p lib H fs kind v out)
      (stores : Changes [(a, 32)] m1 out)
      (start : readLE out a 8 = b)
      (last : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + ((bs.drop 36).length - 32)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + 32 ∨ j = 0 ∧ (bs.drop 36).length = 32) (regs : HeadRegs r a w) :
      Leads p lib ⟨coreAMD64ReadBlockBase + 203#64, w, g, out, fs⟩
        (HeadStep p lib H fs kind v l r m a b size bs 68 203#64) := by
    have step1 := Since.changes (H := H) stores (by simpa using step.owned streamTaken)
    have all : Since H [] [(a, 32), (r 6 + BitVec.ofNat 64 36, 32), (r 4 - 5112#64, 5040)] (0 + 0)
        heap out :=
      (step.parts (by simpa using .inr (.inl .refl))).inside step1 (by simp [Covered, Part.refl])
    have advanced := StreamBlock.advance ⟨streamOwned, data, off, limit⟩ (heap := out) spells
      (n := 32) (by rw [List.length_drop]; exact fit) (by rw [List.length_drop]; omega)
      (copy_trans (step1.copy (step.owned dataTaken) (by simpa using off))
        (step.copy dataTaken (by simpa using by region)))
      (all.owned streamTaken) (all.owned dataTaken) start last next place
    exact .done (.inl ⟨s.next site owns (n := 32) (by decide) (by omega) env all advanced
      (text.moved (n := 32) (step1.copy (step.owned (taken_part (s.since.owned owns.object)
        (by region))) (by simpa using by region)) (by simp)), rfl, rfl, regs⟩)
  have words := step.copy streamTaken (by simpa using by region)
  have code' := env.code .readBlock
  x_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · rw [add_sub_cancel_word] at same
    have full : bs.length = 36 + 32 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    x_run code' 203
    refine finish (j := 0) env (by region) (by x_fact) ?_ (by x_fact)
      (.inr ⟨rfl, by rw [List.length_drop, full]⟩)
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩
    x_fact
    simp [full]
  · x_run code' 203
    refine finish (j := pos + 32) env (by region) (by x_fact) ?_ (by x_fact) (.inl rfl)
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩
    rw [List.length_drop, show pos + 32 + (bs.length - 36 - 32) = pos + (bs.length - 36) by omega]
    x_fact

set_option maxRecDepth 65536 in
/-- The time. -/
theorem headTime (site : BlockSite p r l a b size) (owns : BlockOwns H r a b size m)
    (room : Room H m (failRoom + 1)) (t : State)
    (s : HeadStep p lib H fs kind v l r m a b size bs 68 203#64 t) :
    Leads p lib t (HeadStep p lib H fs kind v l r m a b size bs 72 228#64) := by
  rcases s with ⟨s, at_, fsAt, regs⟩ | wrong
  swap
  · exact .done (.inr wrong)
  obtain ⟨pc, u, g, heap, fsNow⟩ := t
  dsimp only at s at_ fsAt regs
  subst at_ fsNow
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨u4, u3, u5, u12, df, kept⟩ := regs
  have feed := s.feed
  have stackIn := s.since.owned owns.stack
  have objectIn := s.since.owned owns.object
  have room := room.still s.since
  have code' := code .readBlock
  x_run code'
  refine leads_pause (known := fun m2 => Changes [(r 4 - 96#64, 8)] heap m2 ∧
    readLE m2 (r 4 - 96#64) 8 = 2048477#64 ∧ ParseHost p lib H fs kind v m2)
    ⟨by region, by x_fact, env⟩ fun m1 ⟨stores, back, env⟩ => ?_
  have step := Since.changes (H := H) stores (by
    simpa using taken_part stackIn (b := r 4 - 96#64) (k := 8) (by region))
  have feed1 := feed.since step (by simpa using by region) (by simpa using by region)
  have stack1 := step.owned stackIn
  x_read (leads_streamRead (n := 4) (d := r 4 + 18446744073709551540#64) (host := env.host)
    (fail := env.fail)
    (code := env.code) (feed := feed1) (stackTaken := taken_part stack1 (by x_side))
    (dstTaken := taken_part stack1 (by region)) (room := room.still step))
    or (fun none _ thrown => .inr ⟨by
      have := takeBytes_none none
      rw [List.length_drop] at this
      omega, thrown⟩)
    with xs rest q m2 found less same step2 feed2 text
  obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
  rw [List.length_drop] at enough
  have all : Since H [] [(a, 32), (r 6 + BitVec.ofNat 64 68, 4), (r 4 - 5112#64, 5040)] 0 heap
      m2 :=
    (step.parts (by simpa using .inr (.inr (by region)))).inside step2.free (by
      simpa [Covered] using ⟨.inl .refl, .inr (.inr (by region)), .inr (.inr (by region))⟩)
  have code' := env.code .readBlock
  x_run code' 228
  refine leads_pause (known := fun out => Changes [(r 6 + 68#64, 4)] m2 out ∧
    readLE out (r 6 + 68#64) 4 = readLE m2 (r 4 + 18446744073709551540#64) 4 ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by
      x_fact
      exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero]),
      env⟩ fun m3 ⟨stores2, arrived, env⟩ => ?_
  have step3 := Since.changes (H := H) stores2 (by
    simpa using taken_part (all.owned objectIn) (b := r 6 + 68#64) (k := 4) (by region))
  have feed3 := feed2.since step3 (by simpa using by region) (by simpa using by region)
  have moved := text.moved (n := 4) (heap := m3) (copy_field (by decide) arrived) (by simp)
  have next := s.next site owns (n := 4) (by decide) (by omega) env
    (all.inside step3 (by simp [Covered, Part.refl])) feed3 moved
  exact .done (.inl ⟨next, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by
      intro j mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      have held : Keeps saved q ?before := by assumption
      rcases mem with rfl | rfl | rfl
      · exact (held 13 (by decide)).trans (kept 13 (by decide))
      · exact (held 14 (by decide)).trans (kept 14 (by decide))
      · exact (held 15 (by decide)).trans (kept 15 (by decide))⟩⟩)

end BtcLean.Impl.ISA.X86.Parse
