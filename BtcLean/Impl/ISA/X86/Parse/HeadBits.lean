import BtcLean.Impl.ISA.X86.Parse.HeadRoot

/-!
  # The bits and the nonce of a block on x86-64

  Checked claims:
  * `headBits`: the function copies the bits and the nonce from the stream to the
    block, or it throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since Spells add_sub_cancel_word copy_trans copy_append
  taken_part)
open BtcLean.Impl.ISA.RV64.Parse (PairAt Room StreamAt failRoom streamLimit word_add copy_field
  StreamBlock.advance)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b : Word}
  {size k : Nat} {bs : List UInt8} {m heap : Memory} {r u : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
/-- The bits and the nonce. -/
theorem headBits (site : BlockSite p r l a b size) (owns : BlockOwns H r a b size m)
    (room : Room H m (failRoom + 1)) (t : State)
    (s : HeadStep p lib H fs kind v l r m a b size bs 72 228#64 t) :
    Leads p lib t (HeadStep p lib H fs kind v l r m a b size bs 80 331#64) := by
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
  have objectIn := s.since.owned owns.object
  have room := room.still s.since
  have finish {w : Nat → Word} {g : Flags} {out : Memory} {j : Nat}
      (env : ParseHost p lib H fs kind v out)
      (stores : Changes [(a, 32), (r 6 + 72#64, 8)] heap out)
      (low : readLE out (r 6 + 72#64) 4 = readLE heap (b + BitVec.ofNat 64 pos) 4)
      (high : readLE out (r 6 + 76#64) 4 = readLE heap (b + BitVec.ofNat 64 (pos + 4)) 4)
      (start : readLE out a 8 = b)
      (last : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + ((bs.drop 72).length - 8)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + 8 ∨ j = 0 ∧ (bs.drop 72).length = 8) (long : 80 ≤ bs.length)
      (regs : HeadRegs r a w) :
      Leads p lib ⟨coreAMD64ReadBlockBase + 331#64, w, g, out, fs⟩
        (HeadStep p lib H fs kind v l r m a b size bs 80 331#64) := by
    have step := Since.changes (H := H) stores (by
      simpa using ⟨streamTaken, taken_part objectIn (b := r 6 + 72#64) (k := 8) (by region)⟩)
    have all : Since H [] [(a, 32), (r 6 + BitVec.ofNat 64 72, 8), (r 4 - 5112#64, 5040)] 0 heap
        out :=
      step.parts (by simpa using ⟨.inl .refl, .inr (.inl .refl)⟩)
    have advanced := StreamBlock.advance ⟨streamOwned, data, off, limit⟩ (heap := out) spells
      (n := 8) (by rw [List.length_drop]; exact fit) (by rw [List.length_drop]; omega)
      (step.copy dataTaken (by simpa using ⟨off, by region⟩))
      (all.owned streamTaken) (all.owned dataTaken) start last next place
    have copy : Copy heap out (r 6 + 72#64) (b + BitVec.ofNat 64 pos) 8 :=
      copy_append (n := 4) (k := 4) (copy_field (by decide) low)
        (by
          rw [show r 6 + 72#64 + BitVec.ofNat 64 4 = r 6 + 76#64 by rw [BitVec.add_assoc]; rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add]
          exact copy_field (by decide) high)
    exact .done (.inl ⟨s.next site owns (n := 8) (by decide) (by omega) env all advanced
      ((spells.take 8).moved copy (by simp)), rfl, rfl, regs⟩)
  have code' := code .readBlock
  x_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun no => by omega) fun _ => ?_
  x_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun room4 => ?_
  · x_fail .readBlockThrow using code fail from stackIn, room
    exact .inr ⟨by omega, thrown⟩
  x_run code'
  refine leads_branch (fun same => ?_) fun more => ?_
  · have full : bs.length = 76 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    have code' := code .readBlockThrow
    x_run code' 8
    refine leads_pause (known := fun out => Changes [(a, 32), (r 6 + 72#64, 4)] heap out ∧
      ParseHost p lib H fs kind v out) ⟨by region, env⟩ fun m1 ⟨stores, env⟩ => ?_
    have step := Since.changes (H := H) stores (by
      simpa using ⟨streamTaken, taken_part objectIn (b := r 6 + 72#64) (k := 4) (by region)⟩)
    have ⟨_, fail, _, code, _, _, _, _⟩ := env
    x_fail .readBlockThrow using code fail from (step.owned stackIn), (room.still step)
    exact .inr ⟨by omega, thrown⟩
  x_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun no => by omega) fun _ => ?_
  x_run code'
  rw [word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun room8 => ?_
  · refine leads_pause (known := fun out => Changes [(a, 32), (r 6 + 72#64, 4)] heap out ∧
      ParseHost p lib H fs kind v out) ⟨by region, env⟩ fun m1 ⟨stores, env⟩ => ?_
    have step := Since.changes (H := H) stores (by
      simpa using ⟨streamTaken, taken_part objectIn (b := r 6 + 72#64) (k := 4) (by region)⟩)
    have ⟨_, fail, _, code, _, _, _, _⟩ := env
    x_fail .readBlockThrow using code fail from (step.owned stackIn), (room.still step)
    exact .inr ⟨by omega, thrown⟩
  have long : 80 ≤ bs.length := by omega
  x_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : bs.length = 80 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    x_run code' 331
    refine finish (j := 0) env (by region) ?_ ?_ (by x_fact) ?_ (by x_fact)
      (.inr ⟨rfl, by rw [List.length_drop, full]⟩) long
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩
    · x_fact
      exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero])
    · x_fact
      exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero])
    · x_fact
      simp [full]
  · x_run code' 331
    refine finish (j := pos + 8) env (by region) ?_ ?_ (by x_fact) ?_ (by x_fact) (.inl rfl) long
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩
    · x_fact
      exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero])
    · x_fact
      exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero])
    · rw [List.length_drop,
        show pos + 8 + (bs.length - 72 - 8) = pos + (bs.length - 72) by omega]
      x_fact

end BtcLean.Impl.ISA.X86.Parse
