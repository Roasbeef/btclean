import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Enlarged
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.PushByte

/-!
  # A new block for the height in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `growStored`: the function gets the new block and writes the byte.
  * `growFirst`: the vector had no block.
  * `growMore`: the contents move to the new block.
  * `pushByte`: the vector has one more byte.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u v : Nat → Word} {cell b rest : Word} {n cap size : Nat} {bytes : List UInt8} {x : UInt8}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The function gets the new block and writes the byte. -/
theorem growStored (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (cover : lib.Covers (heapLibrary H))
    (now : Growing p lib H cell n size r v m bytes x rest b cap u heap) (more : bytes.length < size)
    (small : size ≤ 8) (space : ∃ k, H.room m (k + (bytes.length + 1)))
    (next : ∀ d h1 u out, Enlarged p lib H cell n size r v m bytes x rest b d cap heap h1 u out →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1158#64, u, out⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1130#64, u, heap⟩ post := by
  obtain ⟨host, code, held, limit, start, script, u2, u8, u22, u23, u24, u26, u27, kept⟩ := now
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have old : Later p heap heap := .refl
  obtain ⟨k, space⟩ := space
  have space := held.since.room (k + 1) (by rwa [Nat.add_assoc, Nat.add_comm 1])
  have space : ∃ k, H.room heap (k + units size) :=
    ⟨k, by rwa [units_one (n := size) (by omega)]⟩
  have some : 0 < size := by omega
  have fits : size ≤ largeLimit := by unfold largeLimit; omega
  have still := host.keep
  have taken := held.since.owned (taken_part stackTaken (show Part (r 2 - 800#64, 800) _ by region))
  rv_run code'
  rv_heap (leads_new (n := size) cover) with q out same keeps grant
  have deep : r 2 - 800#64 - 4096#64 = r 2 - 4896#64 := by rw [BitVec.sub_sub]; rfl
  rw [deep] at keeps grant
  have frame : Copy heap out (r 2 - 800#64) (r 2 - 800#64) 800 := by
    refine keeps_copy keeps taken ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    region
  have limit' : readLE out (r 2 - 800#64) 8 = 9223372036854775807#64 := by rv_fact
  have start' : readLE out (r 2 - 792#64) 8 = b := by rv_fact
  have script' : readLE out (r 2 - 476#64) 4 = 0#64 := by rv_fact
  have own : Owned p.readable p.writable 1 (q 10, size) :=
    ⟨⟨by simp [Nat.mod_one], ⟨grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).1⟩⟩,
      ⟨grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).2⟩⟩
  have fresh : Unused H heap (q 10, size) := unused_grant grant
  have gap : Apart (q 10, size) (r 2 - 800#64, 800) := fresh.apart taken
  have place := owned_slice own (o := bytes.length) (k := 1) (by omega)
  have part : Part (q 10 + BitVec.ofNat 64 bytes.length, 1) (q 10, size) := part_slice (by omega)
  have gap' := gap.mono part
  rv_run code' 1158
  refine leads_pause (known := fun fin => Host p lib cell fin ∧
    Linked p CoreBlockRV64.image fin ∧ Later p heap fin ∧ Changes [(q 10, size)] out fin ∧
    fin (q 10 + word bytes.length) = x.toBitVec ∧
      readLE fin (r 2 - 800#64) 8 = 9223372036854775807#64 ∧
      readLE fin (r 2 - 792#64) 8 = b ∧ readLE fin (r 2 - 476#64) 4 = 0#64)
    ⟨by assumption, by assumption, by assumption, by region, read_one ?_ rfl, by rv_fact,
      by rv_fact, by rv_fact⟩ ?_
  · rv_fact
    simp
  rintro fin ⟨host, code, later, stores, byte, limit, start, script⟩
  refine next _ out _ fin ⟨host, code, held, grant, fresh, own, stores, byte, later, limit, start,
    script, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_10 => rv_keeps
  case refine_7 => 
    rv_fact
    rw [BitVec.ofNat_add]
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The vector had no block. -/
theorem growFirst {d : Word} {h0 h1 : Memory}
    (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (now : Enlarged p lib H cell n size r v m [] x rest 0#64 d 0 h0 h1 u heap) (more : 0 < size)
    (small : size ≤ 8)
    (next : ∀ u heap d, Numeral p lib H cell n r v m [x] d size u heap → u 22 = rest →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1082#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1158#64, u, heap⟩ post := by
  have ⟨host, code, held, grant, fresh, own, stores, byte, later, limit, start, script, u2, u8, u10,
    u15, u22, u23, u25, u26, u27, kept⟩ := now
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have start : readLE heap (r 2 - 792#64) 8 = 0#64 := start
  rv_run code' 1168
  rv_run code' 1168
  have block := held.renewed (R := [])
    (taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)) (by region) (by simp)
    grant more (by omega) own stores (fun i lt => absurd lt (by simp)) byte (.inl ⟨rfl, rfl⟩) later
  exact growEnd stack stackTaken block small host code limit script
    (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    fun u heap => next u heap d

set_option maxRecDepth 65536 in
/-- The function copies the contents and frees the old block. -/
theorem growMore {d : Word} {h0 h1 : Memory}
    (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (some : 0 < bytes.length)
    (now : Enlarged p lib H cell n size r v m bytes x rest b d bytes.length h0 h1 u heap)
    (more : bytes.length < size) (small : size ≤ 8)
    (next : ∀ u heap d, Numeral p lib H cell n r v m (bytes ++ [x]) d size u heap → u 22 = rest →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1082#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1158#64, u, heap⟩ post := by
  have ⟨host, code, held, grant, fresh, own, stores, byte, later, limit, start, script, u2, u8, u10,
    u15, u22, u23, u25, u26, u27, kept⟩ := now
  have code' := code .contextualCheckBlock
  have ⟨vector, new, since, _⟩ := held
  have ⟨_, _, _, _, _, wrap, blockOwn, live, text⟩ := vector
  have blockTaken := vector.taken
  have ⟨nonzero, live⟩ : b ≠ 0#64 ∧ H.block h0 b bytes.length := by
    rcases live with ⟨none, _⟩ | ⟨_, live⟩
    · omega
    · exact live
  have stored : Since H [] [(d, size)] 0 h1 heap := .changes stores (by
    simpa using Heap.block_owned grant.live)
  have takenD : H.Owned heap d size := stored.owned (Heap.block_owned grant.live)
  have old := (Since.grant grant).trans (d := 0) stored (by simp) (by simpa using .inr fresh)
  have taken := since.owned (taken_part stackTaken (show Part (r 2 - 4896#64, 4896) _ by region))
  have blockNow := old.owned blockTaken
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have gapB : Apart (b, bytes.length) (r 2 - 17488#64, 17488) := new.apart stackTaken
  have gapD : Apart (d, size) (r 2 - 17488#64, 17488) := (fresh.since since).apart stackTaken
  have gapBD : Apart (d, size) (b, bytes.length) := fresh.apart blockTaken
  have ownD : Owned p.readable p.writable 1 (d, bytes.length) := by
    have := owned_slice own (o := 0) (k := bytes.length) (by omega)
    rwa [BitVec.add_zero] at this
  have partD : Part (d, bytes.length) (d, size) := by
    have := part_slice (a := d) (n := size) (o := 0) (k := bytes.length) (by omega)
    rwa [BitVec.add_zero] at this
  have src := blockOwn.toShown
  have gapD' := gapD.mono partD
  have small' : bytes.length < 2 ^ 64 := by omega
  have still := host.keep
  clear stores
  have some' := toInt_small (a := bytes.length) (by omega)
  rv_run code'
  refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
  swap
  · omega
  rv_run code'
  rv_call (leads_move (n := bytes.length) (al := 1) (be := 1) moves) with q mid changes moved
  rv_run code'
  rw [add_sub_cancel_word]
  have deep : r 2 - 800#64 - 4096#64 = r 2 - 4896#64 := by rw [BitVec.sub_sub]; rfl
  have moved := moved.2
  rw [deep] at changes
  refine leads_pause (known := fun fin => Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧
    Later p h0 fin ∧ (∃ one two, Changes [(r 2 - 784#64, 8)] heap one ∧
      Changes [(d, bytes.length), (r 2 - 4896#64, 4096)] one two ∧
      Copy one two d b bytes.length ∧ Changes [(r 2 - 784#64, 8)] two fin) ∧
      readLE fin (r 2 - 800#64) 8 = 9223372036854775807#64 ∧ readLE fin (r 2 - 784#64) 8 = d ∧
      readLE fin (r 2 - 476#64) 4 = 0#64)
    ⟨by assumption, by assumption, by assumption,
      ⟨_, _, by region, changes, moved, by region⟩, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  clear changes moved
  rintro fin ⟨host, code, later, ⟨one, two, step1, step2, moved, step3⟩, limit, start, script⟩
  have slot : Part (r 2 - 784#64, 8) (r 2 - 17488#64, 17488) := by region
  have low : Part (r 2 - 4896#64, 4096) (r 2 - 17488#64, 17488) := by region
  have rest : Part (d + word bytes.length, 1) (d, size) := part_slice (by omega)
  have copied : Copy h0 fin d b bytes.length := by
    have first : Copy h0 h1 b b bytes.length := keeps_copy grant.keeps blockTaken (by
      simpa using (gapB.mono_right low).symm)
    have second : Copy h1 heap b b bytes.length := changes_copy now.stores (by simpa using gapBD)
    have third : Copy heap one b b bytes.length := changes_copy step1 (by
      simpa using (gapB.mono_right slot).symm)
    exact copy_keep (copy_trans moved (copy_trans third (copy_trans second first))) step3 (by
      simpa using (gapD'.mono_right slot).symm)
  have byte : fin (d + word bytes.length) = x.toBitVec := by
    rw [← byte]
    have one' := changes_copy (a := d + word bytes.length) (n := 1) step1 (by
      simpa using ((gapD.mono rest).mono_right slot).symm)
    have apart := slice_apart (a := d) (o := 0) (k := bytes.length) (q := bytes.length) (j := 1)
      (by omega) (by omega)
    rw [BitVec.add_zero] at apart
    have two' := changes_copy (a := d + word bytes.length) (n := 1) step2 (by
      simpa using ⟨apart.symm, ((gapD.mono rest).mono_right low).symm⟩)
    have three' := changes_copy (a := d + word bytes.length) (n := 1) step3 (by
      simpa using ((gapD.mono rest).mono_right slot).symm)
    have := copy_trans three' (copy_trans two' one') 0 (by omega)
    rwa [BitVec.add_zero] at this
  have all : Changes [(d, size), (r 2 - 784#64, 8), (r 2 - 4896#64, 4096)] heap fin :=
    ((step1.parts (by simp [Part.refl])).trans (step2.parts (by simp [Part.refl, partD]))).trans
      (step3.parts (by simp [Part.refl]))
  have takenNow := old.owned taken
  have step : Since H [] _ 0 heap fin := .changes all (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨takenD, taken_part takenNow (by region), taken_part takenNow (by region)⟩)
  have live2 : H.block fin b bytes.length :=
    step.blocks _ _ some nonzero (old.blocks _ _ some nonzero live (by simp)) (by simp)
  have takenFin := step.owned (taken_part takenNow (show Part (r 2 - 800#64, 800) _ by region))
  have still := host.keep
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  rv_heap (leads_delete (n := bytes.length) cover) with q' out same keeps release
  rw [deep] at keeps
  have release : H.Release [(r 2 - 800#64 - 4096#64, 4096)] fin out b bytes.length := release
  rw [deep] at release
  have frame : Copy fin out (r 2 - 800#64) (r 2 - 800#64) 800 := by
    refine keeps_copy keeps takenFin ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  have limit' : readLE out (r 2 - 800#64) 8 = 9223372036854775807#64 := by rv_fact
  have start' : readLE out (r 2 - 784#64) 8 = d := by rv_fact
  have script' : readLE out (r 2 - 476#64) 4 = 0#64 := by rv_fact
  have whole := (now.stores.parts (by simp [Part.refl])).trans all
  have block := held.renewed (R := [(r 2 - 784#64, 8), (r 2 - 4896#64, 4096)])
    (taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)) (by region) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by region, by region⟩) grant more (by omega) own whole copied byte
    (.inr ⟨some, release⟩) later
  clear whole
  have code' := code .contextualCheckBlock
  rv_run code' 1168
  exact growEnd stack stackTaken block small host code limit' script' (by rv_fact) (by rv_fact)
    (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) fun u heap => next u heap d

/-- One more byte of the vector. -/
theorem pushByte {k : Nat} (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (space : ∃ k, H.room m (k + (bytes.length + 1)))
    (now : Numeral p lib H cell n r v m bytes b cap u heap) (few : bytes.length ≤ 4)
    (u22 : u 22 = BitVec.ofNat 64 k) (u23 : u 23 = b + BitVec.ofNat 64 cap)
    (next : ∀ u heap b cap,
      Numeral p lib H cell n r v m (bytes ++ [UInt8.ofNat (k % 256)]) b cap u heap →
      u 22 = BitVec.ofNat 64 k →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1082#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1092#64, u, heap⟩ post := by
  have fit := now.held.vector.fit
  rcases Nat.lt_or_ge bytes.length cap with left | full
  · exact pushStored stack stackTaken now left u22 u23 fun u heap now u22 =>
      next u heap b cap now u22
  obtain rfl : cap = bytes.length := by omega
  refine growStart stack stackTaken now u22 u23 fun u heap size grow more limit => ?_
  refine growStored stack stackTaken cover grow more (by omega) space fun d h1 u out done => ?_
  rcases Nat.eq_zero_or_pos bytes.length with none | some
  · obtain rfl := List.length_eq_zero_iff.mp none
    obtain rfl : b = 0#64 := by
      rcases done.held.vector.live with ⟨_, eq⟩ | ⟨some, _⟩
      · exact eq
      · exact absurd some (by simp)
    exact growFirst stack stackTaken done more (by omega) fun u heap d now u22 =>
      next u heap d size now u22
  · exact growMore stack stackTaken cover moves some done more (by omega) fun u heap d now u22 =>
      next u heap d size now u22

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
