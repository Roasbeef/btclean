import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.SignTest

/-!
  # The zero byte behind the height in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `signPlaced`: the block has room for the byte.
  * `signGrown`: the contents move to a new block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u v : Nat → Word} {cell b : Word} {n cap spent : Nat} {bytes : List UInt8}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The block has room for the zero byte. -/
theorem signPlaced (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (now : Spelled p lib H cell r v m spent bytes b cap u heap) (left : bytes.length < cap)
    (few : cap ≤ 8) (u24 : u 24 = 0#64) (u15 : u 15 = b + BitVec.ofNat 64 cap)
    (next : ∀ u heap, Spelled p lib H cell r v m spent (bytes ++ [0]) b cap u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1410#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1988#64, u, heap⟩ post := by
  obtain ⟨host, code, held, edge, script, u2, u22, u25, u26, kept⟩ := now
  have whole := taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have gap := held.fresh.apart stackTaken
  have place := owned_slice held.own (o := bytes.length) (k := 1) (by omega)
  have part : Part (b + BitVec.ofNat 64 bytes.length, 1) (b, cap) := part_slice (by omega)
  have gap' := gap.mono part
  have old : Later p heap heap := .refl
  rv_run code' 1410
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · exfalso
    clear * - yes left few
    bv_omega
  rv_run code' 1410
  refine leads_pause (known := fun fin => Changes [(b + word bytes.length, 1)] heap fin ∧
    Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p heap fin ∧
    readLE fin (b + BitVec.ofNat 64 bytes.length) 1 = 0#64 ∧
    readLE fin (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap ∧ readLE fin (r 2 - 476#64) 4 = 0#64)
    ⟨by region, by assumption, by assumption, by assumption, by rv_fact; rfl, by rv_fact,
      by rv_fact⟩ ?_
  rintro fin ⟨stores, host, code, old, byte, edge, script⟩
  refine next _ fin ⟨host, code, held.pushed (R := []) whole (by simp) left stores
    (read_one byte rfl) old, edge, script, ?_, ?_, ?_, ?_, ?_⟩
  case refine_5 => rv_keeps
  case refine_3 =>
    rw [List.length_append, List.length_singleton, BitVec.ofNat_add, ← BitVec.add_assoc]
    rv_fact
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function computes the size of the new block. -/
theorem signSize (now : Spelled p lib H cell r v m spent bytes b bytes.length u heap)
    (some : 0 < bytes.length) (few : bytes.length ≤ 4) (u24 : u 24 = 0#64)
    (u15 : u 15 = b + BitVec.ofNat 64 bytes.length)
    (next : ∀ u, u 2 = r 2 - 800#64 → u 8 = BitVec.ofNat 64 bytes.length → u 22 = 0#64 →
      u 24 = 0#64 →
      u 26 = b → u 27 = BitVec.ofNat 64 (2 * bytes.length) → Keeps steady u v →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 2450#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1988#64, u, heap⟩ post := by
  obtain ⟨host, code, held, edge, script, u2, u22, u25, u26, kept⟩ := now
  have code' := code .contextualCheckBlock
  have twice : BitVec.ofNat 64 bytes.length <<< 1 = BitVec.ofNat 64 (2 * bytes.length) := by
    clear * - few
    bv_omega
  rv_run code'
  rv_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun yes => absurd yes ?_) fun _ => ?_
  · clear * - few
    bv_omega
  rv_run code'
  refine leads_branch (fun yes => absurd yes ?_) fun _ => ?_
  · clear * - few some
    bv_omega
  rv_run code'
  rw [twice]
  refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
  swap
  · clear * - few
    bv_omega
  rv_run code'
  refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
  swap
  · clear * - few
    bv_omega
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_7 => rv_keeps
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function gets a new block, copies the contents, writes the zero byte and frees the old
block. -/
theorem signMoved (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (space : ∃ j, H.room m (j + (spent + 1)))
    (host : Host p lib cell heap) (code : Linked p CoreBlockRV64.image heap)
    (held : HeldBlock p H (room r) m spent bytes b bytes.length heap)
    (script : readLE heap (r 2 - 476#64) 4 = 0#64) (few : bytes.length ≤ 4)
    (u2 : u 2 = r 2 - 800#64) (u8 : u 8 = BitVec.ofNat 64 bytes.length)
    (u22 : u 22 = 0#64) (u24 : u 24 = 0#64) (u26 : u 26 = b)
    (u27 : u 27 = BitVec.ofNat 64 (2 * bytes.length)) (kept : Keeps steady u v)
    (next : ∀ u heap d, Host p lib cell heap → Linked p CoreBlockRV64.image heap →
      HeldBlock p H (room r) m (spent + 1) (bytes ++ [0]) d (2 * bytes.length) heap →
      readLE heap (r 2 - 476#64) 4 = 0#64 → u 2 = r 2 - 800#64 → u 22 = 0#64 → u 23 = d →
      u 25 = d + BitVec.ofNat 64 (bytes.length + 1) →
      u 27 = BitVec.ofNat 64 (2 * bytes.length) → Keeps steady u v →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 2520#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 2450#64, u, heap⟩ post := by
  have whole := taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have old : Later p heap heap := .refl
  have some := held.some
  obtain ⟨j, space⟩ := space
  have room1 := held.since.room (j + 1) (by rwa [Nat.add_assoc, Nat.add_comm 1])
  have space : ∃ k, H.room heap (k + units (2 * bytes.length)) :=
    ⟨j, by rwa [units_one (n := 2 * bytes.length) (by omega)]⟩
  have fits : 2 * bytes.length ≤ largeLimit := by unfold largeLimit; omega
  have some' : 0 < 2 * bytes.length := by omega
  have still := host.keep
  have taken := held.since.owned (taken_part stackTaken (show Part (r 2 - 800#64, 800) _ by region))
  rv_run code'
  rv_heap (leads_new (n := 2 * bytes.length) cover) with q0 out same keeps grant
  have deep : r 2 - 800#64 - 4096#64 = r 2 - 4896#64 := by rw [BitVec.sub_sub]; rfl
  rw [deep] at keeps grant
  have frame : Copy heap out (r 2 - 800#64) (r 2 - 800#64) 800 := by
    refine keeps_copy keeps taken ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    region
  have script' : readLE out (r 2 - 476#64) 4 = 0#64 := by rv_fact
  have own : Owned p.readable p.writable 1 (q0 10, 2 * bytes.length) :=
    ⟨⟨by simp [Nat.mod_one], ⟨grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).1⟩⟩,
      ⟨grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).2⟩⟩
  have fresh : Unused H heap (q0 10, 2 * bytes.length) := unused_grant grant
  have gapD : Apart (q0 10, 2 * bytes.length) (r 2 - 17488#64, 17488) :=
    (fresh.since held.since).apart stackTaken
  have place := owned_slice own (o := bytes.length) (k := 1) (by omega)
  have part : Part (q0 10 + BitVec.ofNat 64 bytes.length, 1) (q0 10, 2 * bytes.length) :=
    part_slice (by omega)
  have gap' := gapD.mono part
  have blockTaken := Heap.block_owned held.live
  have gapB : Apart (b, bytes.length) (r 2 - 17488#64, 17488) := held.fresh.apart stackTaken
  have gapBD : Apart (q0 10, 2 * bytes.length) (b, bytes.length) := fresh.apart blockTaken
  have ownD : Owned p.readable p.writable 1 (q0 10, bytes.length) := by
    have := owned_slice own (o := 0) (k := bytes.length) (by omega)
    rwa [BitVec.add_zero] at this
  have partD : Part (q0 10, bytes.length) (q0 10, 2 * bytes.length) := by
    have := part_slice (a := q0 10) (n := 2 * bytes.length) (o := 0) (k := bytes.length) (by omega)
    rwa [BitVec.add_zero] at this
  have src := held.own.toShown
  have gapD' := gapD.mono partD
  have plus : (BitVec.ofNat 64 bytes.length).toInt = bytes.length := toInt_small (by omega)
  have bound : bytes.length < 2 ^ 64 := by omega
  rv_run code' 2478
  rv_run code'
  refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
  swap
  · omega
  rv_run code'
  rv_call (leads_move (n := bytes.length) (al := 1) (be := 1) moves) with q mid changes moved
  rv_run code'
  rw [deep] at changes
  have moved := moved.2
  obtain ⟨one, step1, zero, step2, moved⟩ :
      ∃ one, Changes [(q0 10 + word bytes.length, 1)] out one ∧
        readLE one (q0 10 + BitVec.ofNat 64 bytes.length) 1 = 0#64 ∧
        Changes [(q0 10, bytes.length), (r 2 - 4896#64, 4096)] one mid ∧
        Copy one mid (q0 10) b bytes.length :=
    ⟨_, by region, by rv_fact; rfl, changes, moved⟩
  clear changes
  have low : Part (r 2 - 4896#64, 4096) (r 2 - 17488#64, 17488) := by region
  have copied : Copy heap mid (q0 10) b bytes.length := by
    have first : Copy heap out b b bytes.length := keeps_copy keeps blockTaken (by
      simpa using (gapB.mono_right low).symm)
    have second : Copy out one b b bytes.length := changes_copy step1 (by
      simpa using gapBD.mono part)
    exact copy_trans moved (copy_trans second first)
  have byte : mid (q0 10 + word bytes.length) = (0 : UInt8).toBitVec := by
    rw [← read_one (x := 0) zero rfl]
    have apart := slice_apart (a := q0 10) (o := 0) (k := bytes.length) (q := bytes.length) (j := 1)
      (by omega) (by omega)
    rw [BitVec.add_zero] at apart
    have := changes_copy (a := q0 10 + word bytes.length) (n := 1) step2 (by
      simpa using ⟨apart.symm, (gap'.mono_right low).symm⟩) 0 (by omega)
    rwa [BitVec.add_zero] at this
  have all : Changes [(q0 10, 2 * bytes.length), (r 2 - 4896#64, 4096)] out mid :=
    (step1.parts (by simpa using .inl part)).trans (step2.parts (by simp [Part.refl, partD]))
  have liveD := grant.live
  have takenOut : H.Owned out (r 2 - 4896#64) 4896 := fun i lt =>
    grant.taken _ (held.since.owned
      (taken_part stackTaken (show Part (r 2 - 4896#64, 4896) _ by region)) i lt)
  have step : Since H [] _ 0 out mid := .changes all (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Heap.block_owned grant.live, taken_part takenOut (by region)⟩)
  have live : H.block mid b bytes.length :=
    step.blocks _ _ some held.nonzero (grant.blocks _ _ held.live) (by simp)
  have takenMid := step.owned (taken_part takenOut (show Part (r 2 - 800#64, 800) _ by region))
  have script1 : readLE mid (r 2 - 476#64) 4 = 0#64 := by
    have := changes_copy (a := r 2 - 800#64) (n := 800) all (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by region, by region⟩)
    rv_fact
  rv_heap (leads_delete (n := bytes.length) cover) with q' fin same keeps' release
  rw [deep] at keeps'
  have release : H.Release [(r 2 - 800#64 - 4096#64, 4096)] mid fin b bytes.length := release
  rw [deep] at release
  have frame : Copy mid fin (r 2 - 800#64) (r 2 - 800#64) 800 := by
    refine keeps_copy keeps' takenMid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  have script2 : readLE fin (r 2 - 476#64) 4 = 0#64 := by rv_fact
  have block := held.renewed (R := [(r 2 - 4896#64, 4096)]) whole (by region) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    region) grant (by omega) (by omega) own all copied byte release old
  clear all frame old step1 step2
  refine next q' fin (q0 10) host code block script2 ?_ ?_ ?_ ?_ ?_ ?_
  case refine_6 => rv_keeps
  case refine_4 =>
    rv_fact
    rw [BitVec.ofNat_add]
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function stores the end of the new block. -/
theorem signEnd {d : Word} {size : Nat}
    (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (block : HeldBlock p H (room r) m spent (bytes ++ [0]) d size heap)
    (script : readLE heap (r 2 - 476#64) 4 = 0#64) (u2 : u 2 = r 2 - 800#64) (u22 : u 22 = 0#64)
    (u23 : u 23 = d)
    (u25 : u 25 = d + BitVec.ofNat 64 (bytes.length + 1)) (u27 : u 27 = BitVec.ofNat 64 size)
    (kept : Keeps steady u v)
    (next : ∀ u heap, Spelled p lib H cell r v m spent (bytes ++ [0]) d size u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1410#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 2520#64, u, heap⟩ post := by
  have whole := taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have old : Later p heap heap := .refl
  rv_run code' 1410
  refine leads_pause (known := fun last => Changes [(r 2 - 792#64, 8)] heap last ∧
    Host p lib cell last ∧ Linked p CoreBlockRV64.image last ∧ Later p heap last ∧
    readLE last (r 2 - 792#64) 8 = d + BitVec.ofNat 64 (size) ∧
      readLE last (r 2 - 476#64) 4 = 0#64)
    ⟨by region, by assumption, by assumption, by assumption, by rv_fact, by rv_fact⟩ ?_
  rintro last ⟨stores, host, code, old, edge, script⟩
  refine next _ last ⟨host, code, block.stack whole stores (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    region) old, edge, script, ?_, ?_, ?_, ?_, ?_⟩
  case refine_5 => rv_keeps
  case refine_3 =>
    rw [List.length_append, List.length_singleton]
    rv_fact
  all_goals rv_fact

/-- The contents move to a new block. -/
theorem signGrown (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (space : ∃ j, H.room m (j + (spent + 1)))
    (now : Spelled p lib H cell r v m spent bytes b bytes.length u heap)
    (few : bytes.length ≤ 4) (u24 : u 24 = 0#64) (u15 : u 15 = b + BitVec.ofNat 64 bytes.length)
    (next : ∀ u heap d k, Spelled p lib H cell r v m (spent + 1) (bytes ++ [0]) d k u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1410#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1988#64, u, heap⟩ post := by
  refine signSize now now.held.some few u24 u15 fun u u2 u8 u22 u24 u26 u27 kept => ?_
  refine signMoved stack stackTaken cover moves space now.host now.code now.held now.script few u2
    u8 u22 u24 u26 u27 kept fun u heap d host code held script u2 u22 u23 u25 u27 kept => ?_
  exact signEnd stack stackTaken host code held script u2 u22 u23 u25 u27 kept fun u heap now =>
    next u heap d _ now

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
