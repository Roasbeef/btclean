import BtcLean.Impl.ISA.X86.Chain.ContextBlock.PushGrown
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.SignTest

/-!
  # The sign byte of the height in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `signPlaced`: the block has room for the sign byte.
  * `signStored`: the function gets a new block and writes the sign byte.
  * `signMoved`: the function copies the contents and frees the old block.
  * `signByte`: the function appends the sign byte.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (HeldBlock HeldVector Later Unused add_sub_cancel_word keeps_copy
  ofNat_zero owned_slice part_slice read_one taken_part unused_grant)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {n cap size : Nat} {bytes : List UInt8}
  {post : State → Prop}

/-- The sign byte of a height is zero. -/
theorem no_sign (height : n < 2 ^ 31) : (BitVec.ofNat 64 n >>> 63).setWidth 32 <<< 7 = 0#32 := by
  have flat : BitVec.ofNat 64 n >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    change _ = 0
    omega
  rw [flat]
  rfl

set_option maxRecDepth 65536 in
/-- The block has room for the sign byte. -/
theorem signPlaced (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (height : n < 2 ^ 31)
    (now : Numeral p H n r m bytes b cap u heap) (left : bytes.length < cap)
    (u1 : u 1 = b + BitVec.ofNat 64 bytes.length) (u13 : u 13 = 0#64)
    (next : ∀ u g heap, Spelled p H r m bytes.length (bytes ++ [0]) b cap u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2064#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2856#64, u, g, heap, fs⟩ post := by
  have edge' := now.edge
  have ⟨⟨code, index, manager, u4, u5, u12, df⟩, held, few, script, u3, u14⟩ := now
  have ⟨vector, fresh, since, same⟩ := held
  have ⟨first, last, edge, fit, small, wrap, own, live, text⟩ := vector
  have code' := code .contextualCheckBlock
  have gap := fresh.apart stackTaken
  have place : Owned (reads p) (writes p) 1 (b + BitVec.ofNat 64 bytes.length, 1) :=
    owned_slice own (o := bytes.length) (k := 1) (by omega)
  have part : Part (b + BitVec.ofNat 64 bytes.length, 1) (b, cap) := part_slice (by omega)
  have gap' := gap.mono part
  have old : Later (user p) heap heap := .refl
  have other : b + BitVec.ofNat 64 cap ≠ b + BitVec.ofNat 64 bytes.length := by
    clear * - left few
    bv_omega
  have flat := no_sign height
  x_run code' 2043 3454
  refine leads_branch (fun yes => absurd yes other) fun _ => ?_
  x_run code' 2043
  have size : b + (BitVec.ofNat 64 bytes.length + 1#64) - b =
      BitVec.ofNat 64 (bytes ++ [0]).length := by
    rw [← BitVec.ofNat_add, add_sub_cancel_word, List.length_append]
    rfl
  have last' : b + (BitVec.ofNat 64 bytes.length + 1#64) =
      b + BitVec.ofNat 64 (bytes ++ [0]).length := by
    rw [← BitVec.ofNat_add, List.length_append]
    rfl
  simp only [add_sub_cancel_word, flat, size] at code old ⊢
  rw [last']
  refine leads_pause (known := fun fin => Desk p r u fin ∧ readLE fin (r 4 - 412#64) 4 = 0#64 ∧
    HeldBlock (user p) H (room r) m bytes.length (bytes ++ [0]) b cap fin ∧
    readLE fin (r 4 - 760#64) 8 = .ofNat 64 cap)
    ⟨⟨by assumption, by x_fact, by x_fact, u4, u5, u12, df⟩, by x_fact, ?_, by x_fact⟩ ?_
  · refine HeldBlock.pushed (R := [(r 4 - 760#64, 8)]) (held.block (by omega))
      (taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region))
      (by simpa using by region) left (by region) (read_one ?_ rfl) (by assumption)
    x_fact
    rfl
  rintro fin ⟨desk, script, held, count⟩
  refine counted stack stackTaken (by rw [List.length_append, List.length_singleton]; omega) held
    (desk.keep (l := [4, 5, 12, 48]) ?_ (by decide)) script count ?_ ?_ ?_ ?_ next
  · x_keeps
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The function gets a new block and writes the sign byte. -/
theorem signStored (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (height : n < 2 ^ 31)
    (now : Numeral p H n r m bytes b bytes.length u heap) (some : 0 < bytes.length)
    (few : bytes.length ≤ 4) (space : ∃ k, H.room m (k + (bytes.length + 1)))
    (u1 : u 1 = b + BitVec.ofNat 64 bytes.length) (u13 : u 13 = 0#64)
    (next : ∀ u g heap d h0 h1,
      Renewing p H r m bytes 0 b d bytes.length (2 * bytes.length) h0 h1 heap →
      Desk p r u heap → readLE heap (r 4 - 412#64) 4 = 0#64 →
      readLE heap (r 4 - 760#64) 8 = BitVec.ofNat 64 (2 * bytes.length) →
      u 1 = d + BitVec.ofNat 64 (bytes.length + 1) → u 3 = b →
      u 8 = BitVec.ofNat 64 (bytes.length + 1) → u 9 = d → u 0 = d → u 13 = 0#64 →
      u 14 = BitVec.ofNat 64 bytes.length →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 3546#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2856#64, u, g, heap, fs⟩ post := by
  have edge' := now.edge
  have first := now.held.vector.first
  have ⟨⟨code, _, _, u4, u5, u12, df⟩, held, _, _, u3, u14⟩ := now
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .contextualCheckBlock
  obtain ⟨k', space⟩ := space
  have flat := no_sign height
  have old : Later (user p) heap heap := .refl
  x_run code' 3454
  x_run code' 3526
  simp only [add_sub_cancel_word]
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · exfalso
    clear * - yes few
    bv_omega
  x_run code' 3526
  refine leads_branch (fun none => absurd (ofNat_zero (by omega) none) (by omega)) fun _ => ?_
  have twice : BitVec.ofNat 64 bytes.length + BitVec.ofNat 64 bytes.length =
      BitVec.ofNat 64 (2 * bytes.length) := by
    rw [← BitVec.ofNat_add, Nat.two_mul]
  have one : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := toNat_small (by omega)
  have two : (BitVec.ofNat 64 (2 * bytes.length)).toNat = 2 * bytes.length :=
    toNat_small (by omega)
  x_run code' 3526
  simp only [twice, one, two, show bytes.length ≤ 2 * bytes.length from by omega,
    show 2 * bytes.length ≤ 9223372036854775807 from by omega, ↓reduceIte, flat] at code' old ⊢
  x_run code'
  refine leads_pause (known := fun fin => Numeral p H n r m bytes b bytes.length u fin ∧
    readLE fin (r 4 - 760#64) 8 = BitVec.ofNat 64 (2 * bytes.length) ∧
    readLE fin (r 4 - 816#64) 8 = 4321819#64)
    ⟨now.store stackTaken (S := [(r 4 - 760#64, 8), (r 4 - 816#64, 8)]) (by region) (by
      simpa using ⟨.inl (by region), .inr (by region)⟩) old, by x_fact, by x_fact⟩ ?_
  clear now code' old edge' first
  rintro mid ⟨now, slot1, ret⟩
  have ⟨⟨code, index, manager, _, _, _, _⟩, held, _, script, _, _⟩ := now
  have fits : 2 * bytes.length ≤ largeLimit := by unfold largeLimit; omega
  have more : 0 < 2 * bytes.length := by omega
  have space := held.since.room (k' + 1) (by rwa [Nat.add_assoc, Nat.add_comm 1])
  have space : ∃ k, H.room mid (k + units (2 * bytes.length)) :=
    ⟨k', by rwa [units_one (n := 2 * bytes.length) (by omega)]⟩
  have old : Later (user p) mid mid := .refl
  x_heap (leads_new (n := 2 * bytes.length) heaps) with q out same keeps grant
  rw [show r 4 + 18446744073709546704#64 = r 4 - 4912#64 from by bv_omega] at keeps grant
  obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
  rw [q0] at grant
  have taken := taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region)
  have mine := held.since.owned (taken_part stackTaken (show Part (r 4 - 800#64, 736) _ by region))
  have own : Owned (reads p) (writes p) 1 (d, 2 * bytes.length) :=
    ⟨⟨by simp [Nat.mod_one], ⟨grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).1⟩⟩,
      ⟨grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).2⟩⟩
  have fresh : Unused H mid (d, 2 * bytes.length) := unused_grant grant
  have gap : Apart (d, 2 * bytes.length) (r 4 - 800#64, 736) := fresh.apart mine
  have part : Part (d + BitVec.ofNat 64 bytes.length, 1) (d, 2 * bytes.length) :=
    part_slice (by omega)
  have place : Owned (reads p) (writes p) 1 (d + BitVec.ofNat 64 bytes.length, 1) :=
    owned_slice own (o := bytes.length) (k := 1) (by omega)
  have gap' := gap.mono part
  have frame : Copy mid out (r 4 - 800#64) (r 4 - 800#64) 736 := keeps_copy keeps mine (by
    simpa using by region)
  have ⟨index, manager, script, slot1⟩ : readLE out (r 4 - 800#64) 8 = r 1 ∧
      readLE out (r 4 - 792#64) 8 = r 2 ∧ readLE out (r 4 - 412#64) 4 = 0#64 ∧
      readLE out (r 4 - 760#64) 8 = BitVec.ofNat 64 (2 * bytes.length) :=
    ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩
  clear frame ret
  have code' := code .contextualCheckBlock
  x_run code' 3546
  have next' : BitVec.ofNat 64 bytes.length + 1#64 = BitVec.ofNat 64 (bytes.length + 1) :=
    (BitVec.ofNat_add ..).symm
  simp only [next']
  refine leads_pause (known := fun fin =>
    Renewing p H r m bytes 0 b d bytes.length (2 * bytes.length) mid out fin ∧
    Linked p CoreBlockAMD64.image fin ∧ readLE fin (r 4 - 800#64) 8 = r 1 ∧
    readLE fin (r 4 - 792#64) 8 = r 2 ∧ readLE fin (r 4 - 412#64) 4 = 0#64 ∧
    readLE fin (r 4 - 760#64) 8 = BitVec.ofNat 64 (2 * bytes.length))
    ⟨⟨held, taken, by region, ?_, grant, by omega, by omega, own, by region, read_one ?_ rfl,
      by assumption⟩, by assumption, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  · x_fact
    rfl
  rintro fin ⟨renewing, code, index, manager, script, slot1⟩
  refine next _ _ fin d mid out renewing ⟨code, index, manager, ?_, ?_, ?_, ?_⟩ script slot1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals x_fact

/-- The values on the stack that a call must keep. -/
def Kept (r : Nat → Word) (size : Nat) (heap : Memory) : Prop :=
  readLE heap (r 4 - 800#64) 8 = r 1 ∧ readLE heap (r 4 - 792#64) 8 = r 2 ∧
    readLE heap (r 4 - 412#64) 4 = 0#64 ∧ readLE heap (r 4 - 760#64) 8 = BitVec.ofNat 64 size

/-- The block may cost more requests. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.HeldBlock.less {p : Permissions}
    {H : Heap (RV64.CoreSpend.Data p)} {S : Word × Nat} {b : Word} {c d cap : Nat}
    {m heap : Memory} {bytes : List UInt8} (held : HeldBlock p H S m c bytes b cap heap)
    (le : c ≤ d) : HeldBlock p H S m d bytes b cap heap :=
  { held with since := held.since.less le }

set_option maxRecDepth 65536 in
/-- The function copies the contents and frees the old block. -/
theorem signMoved {d : Word} {h0 h1 : Memory} (host : Host p lib fs)
    (heaps : lib.Covers (heapLibrary (native H)))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (some : 0 < bytes.length)
    (few : bytes.length ≤ 4)
    (now : Renewing p H r m bytes 0 b d bytes.length size h0 h1 heap)
    (desk : Desk p r u heap) (script : readLE heap (r 4 - 412#64) 4 = 0#64)
    (slot1 : readLE heap (r 4 - 760#64) 8 = BitVec.ofNat 64 size)
    (u1 : u 1 = d + BitVec.ofNat 64 (bytes.length + 1)) (u3 : u 3 = b)
    (u8 : u 8 = BitVec.ofNat 64 (bytes.length + 1)) (u9 : u 9 = d) (u0 : u 0 = d)
    (u13 : u 13 = 0#64) (u14 : u 14 = BitVec.ofNat 64 bytes.length)
    (next : ∀ u g heap, HeldBlock (user p) H (room r) m (bytes ++ [0]).length (bytes ++ [0]) d size
        heap →
      Desk p r u heap → readLE heap (r 4 - 412#64) 4 = 0#64 →
      readLE heap (r 4 - 760#64) 8 = BitVec.ofNat 64 size →
      u 1 = d + BitVec.ofNat 64 (bytes ++ [0]).length →
      u 8 = BitVec.ofNat 64 (bytes ++ [0]).length → u 9 = d → u 13 = 0#64 →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 3556#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 3546#64, u, g, heap, fs⟩ post := by
  have ⟨code, index, manager, u4, u5, u12, df⟩ := desk
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  have more := now.more
  have mine := now.gap
  have ours : Apart (b, bytes.length) (room r) := now.held.fresh.apart now.taken
  have source : Shown (reads p) 1 (b, bytes.length) := now.held.vector.own.toShown
  have whole : Owned (reads p) (writes p) 1 (d, size) := now.own
  have target := owned_slice whole (o := 0) (k := bytes.length) (by omega)
  rw [BitVec.add_zero] at target
  have mine' := mine.mono (.head more.le : Part (d, bytes.length) (d, size))
  have limit : bytes.length < 2 ^ 64 := by omega
  have wrap := now.held.vector.wrap
  x_run code' 3556
  rw [toInt_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
  x_run code'
  refine leads_pause (known := fun fin =>
    Renewing p H r m bytes 0 b d bytes.length size h0 h1 fin ∧
    Linked p CoreBlockAMD64.image fin ∧ Kept r size fin ∧
    readLE fin (r 4 - 768#64) 8 = d + BitVec.ofNat 64 (bytes.length + 1) ∧
    readLE fin (r 4 - 776#64) 8 = BitVec.ofNat 64 (bytes.length + 1) ∧
    readLE fin (r 4 - 816#64) 8 = 4321897#64) ?_ ?_
  · have inside : ∀ q ∈ [(r 4 - 776#64, 40), (r 4 - 4912#64, 4104)],
        ∃ s ∈ [below r, spills r], Part q s := by
      simpa using ⟨.inr (by region), .inl (by region)⟩
    exact ⟨now.stack (by region) inside old, by assumption, ⟨by x_fact, by x_fact, by x_fact,
      by x_fact⟩, by x_fact, by x_fact, by x_fact⟩
  clear now code code' old index manager script slot1 desk
  rintro mid ⟨now, code, ⟨index, manager, script, slot1⟩, slot2, slot3, ret⟩
  have old : Later (user p) mid mid := .refl
  x_call (leads_move (n := bytes.length) (al := 1) (be := 1) host.bytes) with q out changes
    ⟨_, copied⟩
  rw [show r 4 + 18446744073709546704#64 = r 4 - 4912#64 from by bv_omega] at changes
  replace copied := now.filled copied
  replace now := now.step (Q := [(r 4 - 4912#64, 4096)]) changes (by
    simpa using .inl (by region)) (by assumption)
  have kept' : Kept r size out := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩
  replace slot2 : readLE out (r 4 - 768#64) 8 = d + BitVec.ofNat 64 (bytes.length + 1) := by
    x_fact
  replace slot3 : readLE out (r 4 - 776#64) 8 = BitVec.ofNat 64 (bytes.length + 1) := by
    x_fact
  have code' := code .contextualCheckBlock
  clear changes index manager script slot1 ret
  obtain ⟨index, manager, script, slot1⟩ := kept'
  have old : Later (user p) out out := .refl
  x_run code'
  refine leads_pause (known := fun fin =>
    Renewing p H r m bytes 0 b d bytes.length size h0 h1 fin ∧ Copy h0 fin d b bytes.length ∧
    Linked p CoreBlockAMD64.image fin ∧ Kept r size fin ∧
    readLE fin (r 4 - 752#64) 8 = d + BitVec.ofNat 64 (bytes.length + 1) ∧
    readLE fin (r 4 - 768#64) 8 = d ∧
    readLE fin (r 4 - 776#64) 8 = BitVec.ofNat 64 (bytes.length + 1) ∧
    readLE fin (r 4 - 816#64) 8 = 4321936#64) ?_ ?_
  · have inside : ∀ q ∈ [(r 4 - 776#64, 40), (r 4 - 4912#64, 4104)],
        ∃ s ∈ [below r, spills r], Part q s := by
      simpa using ⟨.inr (by region), .inl (by region)⟩
    exact ⟨now.stack (by region) inside old, now.still copied (by region) inside, by assumption,
      ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, by x_fact, by x_fact⟩
  clear now code' old index manager script slot1 slot2 slot3 copied
  rintro mid ⟨now, copied, code, ⟨index, manager, script, slot1⟩, slot2, slot3, slot4, ret⟩
  have old : Later (user p) mid mid := .refl
  have ⟨nonzero, live⟩ := now.live some
  x_heap (leads_delete (n := bytes.length) heaps) with q' out same keeps release
  rw [show r 4 + 18446744073709546704#64 = r 4 - 4912#64 from by bv_omega] at keeps release
  have block := now.last copied some release same
  have mine := now.owned (taken_part stackTaken (show Part (r 4 - 800#64, 736) _ by region))
  have frame : Copy mid out (r 4 - 800#64) (r 4 - 800#64) 736 := keeps_copy keeps mine (by
    simpa using ⟨by region, by region⟩)
  replace slot2 : readLE out (r 4 - 752#64) 8 = d + BitVec.ofNat 64 (bytes.length + 1) := by
    x_fact
  replace slot3 : readLE out (r 4 - 768#64) 8 = d := by x_fact
  replace slot4 : readLE out (r 4 - 776#64) 8 = BitVec.ofNat 64 (bytes.length + 1) := by x_fact
  have kept' : Kept r size out := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩
  obtain ⟨index, manager, script, slot1⟩ := kept'
  have code' := code .contextualCheckBlock
  clear now copied frame
  x_run code' 3556
  have length : (bytes ++ [0]).length = bytes.length + 1 := by simp
  rw [length] at next
  refine next _ _ out (by simpa using block) ⟨code, index, manager, ?_, ?_, ?_, ?_⟩ script slot1
    ?_ ?_ ?_ ?_
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The function counts the bytes in the new block. -/
theorem signCounted {d : Word} (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (few : bytes.length ≤ 8)
    (held : HeldBlock (user p) H (room r) m bytes.length bytes d size heap) (desk : Desk p r u heap)
    (script : readLE heap (r 4 - 412#64) 4 = 0#64)
    (slot1 : readLE heap (r 4 - 760#64) 8 = BitVec.ofNat 64 size)
    (u1 : u 1 = d + BitVec.ofNat 64 bytes.length) (u8 : u 8 = BitVec.ofNat 64 bytes.length)
    (u9 : u 9 = d) (u13 : u 13 = 0#64)
    (next : ∀ u g heap, Spelled p H r m bytes.length bytes d size u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2064#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 3556#64, u, g, heap, fs⟩ post := by
  have ⟨code, index, manager, u4, u5, u12, df⟩ := desk
  have ⟨sign, zero⟩ := count_small few
  have code' := code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  x_run code' 2064
  simp only [sign, zero] at code old ⊢
  refine leads_pause (known := fun fin => Desk p r u fin ∧ readLE fin (r 4 - 412#64) 4 = 0#64 ∧
    HeldBlock (user p) H (room r) m bytes.length bytes d size fin ∧
    readLE fin (r 4 - 760#64) 8 = .ofNat 64 size ∧
    readLE fin (r 4 - 768#64) 8 = .ofNat 64 bytes.length)
    ⟨⟨by assumption, by x_fact, by x_fact, u4, u5, u12, df⟩, by x_fact, ?_, by x_fact, by x_fact⟩ ?_
  · exact held.stack (taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region))
      (R := [(r 4 - 768#64, 8)]) (by region) (by simpa using by region) old
  rintro fin ⟨desk, script, held, slot1, count⟩
  refine next _ _ fin ⟨desk.keep (l := [4, 5, 12, 48]) ?_ (by decide), held, script, slot1, count,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · x_keeps
  all_goals x_fact

/-- The function appends the sign byte. -/
theorem signByte (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (height : n < 2 ^ 31)
    (now : Numeral p H n r m bytes b cap u heap) (some : 0 < bytes.length)
    (few : bytes.length ≤ 4) (space : ∃ k, H.room m (k + (bytes.length + 1)))
    (u1 : u 1 = b + BitVec.ofNat 64 bytes.length) (u13 : u 13 = 0#64)
    (next : ∀ u g heap b cap,
      Spelled p H r m (bytes ++ [0]).length (bytes ++ [0]) b cap u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2064#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2856#64, u, g, heap, fs⟩ post := by
  have length : (bytes ++ [0]).length = bytes.length + 1 := by simp
  rcases Nat.lt_or_ge bytes.length cap with left | full
  · exact signPlaced stack stackTaken height now left u1 u13 fun u g heap now =>
      next u g heap b cap { now with held := now.held.less (by omega) }
  obtain rfl : cap = bytes.length := Nat.le_antisymm full now.held.vector.fit
  refine signStored host heaps stack stackTaken height now some few space u1 u13
    fun u g heap d h0 h1 now desk script slot1 u1 u3 u8 u9 u0 u13 u14 => ?_
  refine signMoved host heaps stack stackTaken some few now desk script slot1 u1 u3 u8 u9 u0 u13
    u14 fun u g heap held desk script slot1 u1 u8 u9 u13 => ?_
  exact signCounted stack stackTaken (by omega) held desk script slot1 u1 u8 u9 u13
    fun u g heap => next u g heap d _

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
