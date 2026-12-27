import BtcLean.Impl.ISA.X86.Chain.ContextBlock.NewBlock
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.PushByte

/-!
  # A larger vector for the height in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `growStart`: the function computes the size of a new block.
  * `growStored`: the function gets the new block and writes the byte.
  * `growMore`: the function copies the contents and frees the old block.
  * `growEnd`: the function stores the pointers of the new block.
  * `pushByte`: the vector has one more byte.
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
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {n k cap size : Nat} {bytes : List UInt8}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The function computes the size of the new block. -/
theorem growStart (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (now : Numeral p H n r m bytes b bytes.length u heap)
    (u1 : u 1 = b + BitVec.ofNat 64 bytes.length) (u13 : u 13 = BitVec.ofNat 64 k)
    (u15 : u 15 = b + BitVec.ofNat 64 bytes.length)
    (next : ∀ u g heap size, Numeral p H n r m bytes b bytes.length u heap → bytes.length < size →
      size ≤ max 1 (2 * bytes.length) → readLE heap (r 4 - 760#64) 8 = b →
      readLE heap (r 4 - 768#64) 8 = BitVec.ofNat 64 bytes.length →
      readLE heap (r 4 - 776#64) 8 = BitVec.ofNat 64 size → u 13 = BitVec.ofNat 64 k →
      u 15 = b + BitVec.ofNat 64 bytes.length →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1313#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1201#64, u, g, heap, fs⟩ post := by
  have ⟨_, u4, u5, u12, df⟩ := now.desk.regs
  have ⟨u3, u14⟩ := And.intro now.u3 now.u14
  have first := now.held.vector.first
  have few := now.few
  have code' := now.desk.code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  x_run code' 1313
  x_run code' 1313
  simp only [add_sub_cancel_word] at code' old ⊢
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · exfalso
    clear * - yes few
    bv_omega
  x_run code' 1313
  refine leads_pause (known := fun fin => Numeral p H n r m bytes b bytes.length u fin ∧
    readLE fin (r 4 - 760#64) 8 = b ∧ readLE fin (r 4 - 768#64) 8 = BitVec.ofNat 64 bytes.length ∧
    readLE fin (r 4 - 776#64) 8 = 1#64)
    ⟨now.store stackTaken (S := [(r 4 - 776#64, 24)]) (by region)
      (by simpa using .inl (by region)) old,
      by x_fact, by x_fact, by x_fact⟩ ?_
  clear now code' old first
  rintro heap ⟨now, slot1, slot2, slot3⟩
  have code' := now.desk.code .contextualCheckBlock
  refine leads_branch (fun none => ?_) fun some => ?_
  · have none : bytes.length = 0 := ofNat_zero (by omega) none
    refine next _ _ heap 1 (now.keep (l := [3, 4, 5, 12, 14, 48]) ?_ (by decide)) (by omega)
      (by omega) slot1 slot2 slot3 ?_ ?_
    · x_keeps
    all_goals x_fact
  · have some : bytes.length ≠ 0 := fun none => some (by rw [none])
    have twice : BitVec.ofNat 64 bytes.length + BitVec.ofNat 64 bytes.length =
        BitVec.ofNat 64 (2 * bytes.length) := by
      rw [← BitVec.ofNat_add, Nat.two_mul]
    have old : Later (user p) heap heap := .refl
    x_run code' 1313
    have one : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := toNat_small (by omega)
    have two : (BitVec.ofNat 64 (2 * bytes.length)).toNat = 2 * bytes.length :=
      toNat_small (by omega)
    simp only [twice, one, two, show bytes.length ≤ 2 * bytes.length from by omega,
      show 2 * bytes.length ≤ 9223372036854775807 from by omega, ↓reduceIte] at old ⊢
    refine leads_pause (known := fun fin => Numeral p H n r m bytes b bytes.length u fin ∧
      readLE fin (r 4 - 760#64) 8 = b ∧
      readLE fin (r 4 - 768#64) 8 = BitVec.ofNat 64 bytes.length ∧
      readLE fin (r 4 - 776#64) 8 = BitVec.ofNat 64 (2 * bytes.length))
      ⟨now.store stackTaken (S := [(r 4 - 776#64, 8)]) (by region)
      (by simpa using .inl (by region)) old,
        by x_fact, by x_fact, by x_fact⟩ ?_
    clear now code' old slot1 slot2 slot3
    rintro heap ⟨now, slot1, slot2, slot3⟩
    refine next _ _ heap (2 * bytes.length) (now.keep (l := [3, 4, 5, 12, 14, 48]) ?_ (by decide))
      (by omega) (by omega) slot1 slot2 slot3 ?_ ?_
    · x_keeps
    all_goals x_fact

/-- The stack below the function that a call may use, with the return address. -/
abbrev below (r : Nat → Word) : Word × Nat := (r 4 - 4912#64, 4104)

/-- The temporary values of the function. -/
abbrev spills (r : Nat → Word) : Word × Nat := (r 4 - 776#64, 40)

/-- The script is still empty, and RBX and R14 have the number. -/
def Blank (n : Nat) (r u : Nat → Word) (heap : Memory) : Prop :=
  readLE heap (r 4 - 412#64) 4 = 0#64 ∧ u 3 = .ofNat 64 n ∧ u 14 = .ofNat 64 n

/-- The new block in the frame of the function. -/
abbrev Renewing (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory)
    (bytes : List UInt8) (x : UInt8) (b d : Word) (cap size : Nat) (h0 h1 heap : Memory) : Prop :=
  Enlarged (user p) H (room r) (r 4 - 4912#64, 4096) [below r, spills r] (r 4 - 680#64) m
    bytes.length bytes x b d cap size h0 h1 heap

set_option maxRecDepth 65536 in
/-- The function gets the new block and writes the byte. -/
theorem growStored (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (now : Numeral p H n r m bytes b cap u heap)
    (more : bytes.length < size) (small : size ≤ 8)
    (space : ∃ k, H.room m (k + (bytes.length + 1))) (slot1 : readLE heap (r 4 - 760#64) 8 = b)
    (slot2 : readLE heap (r 4 - 768#64) 8 = BitVec.ofNat 64 bytes.length)
    (slot3 : readLE heap (r 4 - 776#64) 8 = BitVec.ofNat 64 size) (u13 : u 13 = BitVec.ofNat 64 k)
    (u15 : u 15 = b + BitVec.ofNat 64 cap)
    (next : ∀ u g heap d h0 h1,
      Renewing p H r m bytes (UInt8.ofNat (k % 256)) b d cap size h0 h1 heap →
      Desk p r u heap → Blank n r u heap → readLE heap (r 4 - 760#64) 8 = b →
      readLE heap (r 4 - 776#64) 8 = BitVec.ofNat 64 size → u 8 = d →
      u 1 = d + BitVec.ofNat 64 (bytes.length + 1) → u 2 = BitVec.ofNat 64 bytes.length →
      u 13 = BitVec.ofNat 64 k → u 15 = b + BitVec.ofNat 64 cap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1340#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1313#64, u, g, heap, fs⟩ post := by
  have ⟨⟨code, _, _, _, u4, u5, u12, df⟩, held, _, _, u3, u14⟩ := now
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .contextualCheckBlock
  obtain ⟨k', space⟩ := space
  have some : 0 < size := by omega
  have fits : size ≤ largeLimit := by unfold largeLimit; omega
  have old : Later (user p) heap heap := .refl
  x_run code'
  refine leads_pause (known := fun fin => Numeral p H n r m bytes b cap u fin ∧
    readLE fin (r 4 - 760#64) 8 = b ∧ readLE fin (r 4 - 768#64) 8 = BitVec.ofNat 64 bytes.length ∧
    readLE fin (r 4 - 776#64) 8 = BitVec.ofNat 64 size ∧
    readLE fin (r 4 - 816#64) 8 = 4319611#64)
    ⟨now.store stackTaken (S := [(r 4 - 816#64, 8)]) (by region) (by
      simpa using .inr (by region)) old, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  clear now code' old slot1 slot2 slot3
  rintro mid ⟨now, slot1, slot2, slot3, ret⟩
  have ⟨⟨code, index, manager, _⟩, held, _, script, _, _⟩ := now
  have space := held.since.room (k' + 1) (by rwa [Nat.add_assoc, Nat.add_comm 1])
  have space : ∃ k, H.room mid (k + units size) := ⟨k', by rwa [units_one (n := size) (by omega)]⟩
  have old : Later (user p) mid mid := .refl
  x_heap (leads_new (n := size) heaps) with q out same keeps grant
  rw [show r 4 + 18446744073709546704#64 = r 4 - 4912#64 from by bv_omega] at keeps grant
  obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
  rw [q0] at grant
  have taken := taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region)
  have mine := held.since.owned (taken_part stackTaken (show Part (r 4 - 800#64, 736) _ by region))
  have own : Owned (reads p) (writes p) 1 (d, size) :=
    ⟨⟨by simp [Nat.mod_one], ⟨grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).1⟩⟩,
      ⟨grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).2⟩⟩
  have fresh : Unused H mid (d, size) := unused_grant grant
  have gap : Apart (d, size) (r 4 - 800#64, 736) := fresh.apart mine
  have part : Part (d + BitVec.ofNat 64 bytes.length, 1) (d, size) := part_slice (by omega)
  have place : Owned (reads p) (writes p) 1 (d + BitVec.ofNat 64 bytes.length, 1) :=
    owned_slice own (o := bytes.length) (k := 1) (by omega)
  have gap' := gap.mono part
  have low := low_eight k
  have frame : Copy mid out (r 4 - 800#64) (r 4 - 800#64) 736 := keeps_copy keeps mine (by
    simpa using by region)
  have ⟨index, manager, script⟩ : readLE out (r 4 - 800#64) 8 = r 1 ∧
      readLE out (r 4 - 792#64) 8 = r 2 ∧ readLE out (r 4 - 412#64) 4 = 0#64 :=
    ⟨by x_fact, by x_fact, by x_fact⟩
  have ⟨slot1, slot2, slot3⟩ : readLE out (r 4 - 760#64) 8 = b ∧
      readLE out (r 4 - 768#64) 8 = BitVec.ofNat 64 bytes.length ∧
      readLE out (r 4 - 776#64) 8 = BitVec.ofNat 64 size := ⟨by x_fact, by x_fact, by x_fact⟩
  clear frame ret
  have code' := code .contextualCheckBlock
  x_run code' 1340
  refine leads_pause (known := fun fin =>
    Renewing p H r m bytes (UInt8.ofNat (k % 256)) b d cap size mid out fin ∧
    Linked p CoreBlockAMD64.image fin ∧ readLE fin (r 4 - 800#64) 8 = r 1 ∧
    readLE fin (r 4 - 792#64) 8 = r 2 ∧ readLE fin (r 4 - 412#64) 4 = 0#64 ∧
    readLE fin (r 4 - 760#64) 8 = b ∧ readLE fin (r 4 - 776#64) 8 = BitVec.ofNat 64 size)
    ⟨⟨held, taken, by region, ?_, grant, more, by omega, own, by region, read_one ?_ low,
      by assumption⟩, by assumption, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  · x_fact
    rw [low]
    simp
  rintro fin ⟨renewing, code, index, manager, script, slot1, slot3⟩
  refine next _ _ fin d mid out renewing ⟨code, index, manager, rfl, ?_, ?_, ?_, ?_⟩
    ⟨script, ?_, ?_⟩ slot1 slot3 ?_ ?_ ?_ ?_ ?_
  case refine_8 =>
    x_fact
    rw [BitVec.ofNat_add]
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The function stores the pointers of the new block. -/
theorem growEnd {d : Word} {x : UInt8}
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (block : HeldBlock (user p) H (room r) m (bytes ++ [x]).length (bytes ++ [x]) d size heap)
    (small : size ≤ 8) (desk : Desk p r u heap) (blank : Blank n r u heap)
    (slot3 : readLE heap (r 4 - 776#64) 8 = BitVec.ofNat 64 size) (u8 : u 8 = d)
    (u1 : u 1 = d + BitVec.ofNat 64 (bytes.length + 1)) (u13 : u 13 = BitVec.ofNat 64 k)
    (next : ∀ u g heap, Numeral p H n r m (bytes ++ [x]) d size u heap →
      u 1 = d + BitVec.ofNat 64 (bytes.length + 1) → u 13 = BitVec.ofNat 64 k →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1183#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1361#64, u, g, heap, fs⟩ post := by
  have ⟨code, index, manager, _, u4, u5, u12, df⟩ := desk
  have ⟨script, u3, u14⟩ := blank
  have code' := code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  x_run code' 1183
  refine leads_pause (known := fun fin => Desk p r u fin ∧ readLE fin (r 4 - 412#64) 4 = 0#64 ∧
    HeldVector (user p) H (room r) (r 4 - 680#64) m (bytes ++ [x]).length (bytes ++ [x]) d size fin)
    ⟨⟨by assumption, by x_fact, by x_fact, desk.regs⟩, by x_fact, ?_⟩ ?_
  · have taken := taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region)
    refine block.vector (vec := r 4 - 680#64) taken (by region) (by region) (by x_fact) ?_ ?_
      (by assumption)
    · rw [List.length_append, List.length_singleton]
      x_fact
    · x_fact
  rintro fin ⟨desk, script, held⟩
  refine next _ _ fin ⟨desk.keep (l := [4, 5, 12, 48]) ?_ (by decide), held, small, script, ?_, ?_⟩
    ?_ ?_
  · x_keeps
  all_goals x_fact

/-- The values on the stack that a call must keep. -/
def Parked (r : Nat → Word) (b : Word) (size : Nat) (heap : Memory) : Prop :=
  readLE heap (r 4 - 800#64) 8 = r 1 ∧ readLE heap (r 4 - 792#64) 8 = r 2 ∧
    readLE heap (r 4 - 412#64) 4 = 0#64 ∧ readLE heap (r 4 - 760#64) 8 = b ∧
    readLE heap (r 4 - 776#64) 8 = BitVec.ofNat 64 size

set_option maxRecDepth 65536 in
/-- The function copies the contents and frees the old block. -/
theorem growMore {d : Word} {h0 h1 : Memory} {x : UInt8} (host : Host p lib fs)
    (heaps : lib.Covers (heapLibrary (native H)))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (small : size ≤ 8)
    (now : Renewing p H r m bytes x b d bytes.length size h0 h1 heap)
    (desk : Desk p r u heap) (blank : Blank n r u heap) (slot1 : readLE heap (r 4 - 760#64) 8 = b)
    (slot3 : readLE heap (r 4 - 776#64) 8 = BitVec.ofNat 64 size) (u8 : u 8 = d)
    (u1 : u 1 = d + BitVec.ofNat 64 (bytes.length + 1)) (u2 : u 2 = BitVec.ofNat 64 bytes.length)
    (u13 : u 13 = BitVec.ofNat 64 k) (u15 : u 15 = b + BitVec.ofNat 64 bytes.length)
    (next : ∀ u g heap, Numeral p H n r m (bytes ++ [x]) d size u heap →
      u 1 = d + BitVec.ofNat 64 (bytes.length + 1) → u 13 = BitVec.ofNat 64 k →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1183#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1340#64, u, g, heap, fs⟩ post := by
  have ⟨code, index, manager, _, u4, u5, u12, df⟩ := desk
  have ⟨script, u3, u14⟩ := blank
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  rcases Nat.eq_zero_or_pos bytes.length with none | some
  · have b0 : b = 0#64 := by
      rcases now.held.vector.live with ⟨_, eq⟩ | ⟨some, _⟩
      · exact eq
      · omega
    rw [none] at u2
    rw [b0] at slot1
    x_run code' 1361
    x_run code' 1361
    have now : Renewing p H r m bytes x b d 0 size h0 h1 heap := by rwa [none] at now
    refine growEnd stack stackTaken (by simpa using now.first) small
      (desk.keep (l := [4, 5, 12, 48]) ?_ (by decide)) ⟨script, ?_, ?_⟩ slot3 ?_ ?_ ?_ next
    · x_keeps
    all_goals x_fact
  · have few := now.more
    have mine := now.gap
    have ours : Apart (b, bytes.length) (room r) := now.held.fresh.apart now.taken
    have source : Shown (reads p) 1 (b, bytes.length) := now.held.vector.own.toShown
    have whole : Owned (reads p) (writes p) 1 (d, size) := now.own
    have target := owned_slice whole (o := 0) (k := bytes.length) (by omega)
    rw [BitVec.add_zero] at target
    have mine' := mine.mono (.head few.le : Part (d, bytes.length) (d, size))
    have limit : bytes.length < 2 ^ 64 := by omega
    have wrap := now.held.vector.wrap
    x_run code' 1361
    rw [toInt_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    x_run code'
    refine leads_pause (known := fun fin =>
      Renewing p H r m bytes x b d bytes.length size h0 h1 fin ∧
      Linked p CoreBlockAMD64.image fin ∧ Parked r b size fin ∧
      readLE fin (r 4 - 768#64) 8 = d + BitVec.ofNat 64 (bytes.length + 1) ∧
      readLE fin (r 4 - 816#64) 8 = 4320762#64)
      ⟨now.stack (Q := [(r 4 - 768#64, 8), (r 4 - 816#64, 8)]) (by region) (by
        simpa using ⟨.inr (by region), .inl (by region)⟩) old, by assumption,
        ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact⟩ ?_
    clear now code code' old index manager script slot1 slot3 desk blank
    rintro mid ⟨now, code, ⟨index, manager, script, slot1, slot3⟩, slot2, ret⟩
    have old : Later (user p) mid mid := .refl
    x_call (leads_move (n := bytes.length) (al := 1) (be := 1) host.bytes) with q out changes
      ⟨_, copied⟩
    rw [show r 4 + 18446744073709546704#64 = r 4 - 4912#64 from by bv_omega] at changes
    replace copied := now.filled copied
    replace now := now.step (Q := [(r 4 - 4912#64, 4096)]) changes (by
      simpa using .inl (by region)) (by assumption)
    have parked : Parked r b size out := ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
    replace slot2 : readLE out (r 4 - 768#64) 8 = d + BitVec.ofNat 64 (bytes.length + 1) := by
      x_fact
    have code' := code .contextualCheckBlock
    clear changes index manager script slot1 slot3 ret
    obtain ⟨index, manager, script, slot1, slot3⟩ := parked
    have old : Later (user p) out out := .refl
    x_run code'
    simp only [add_sub_cancel_word] at code' old ⊢
    refine leads_pause (known := fun fin =>
      Renewing p H r m bytes x b d bytes.length size h0 h1 fin ∧
      Copy h0 fin d b bytes.length ∧ Linked p CoreBlockAMD64.image fin ∧ Parked r b size fin ∧
      readLE fin (r 4 - 752#64) 8 = d + BitVec.ofNat 64 (bytes.length + 1) ∧
      readLE fin (r 4 - 768#64) 8 = d ∧ readLE fin (r 4 - 816#64) 8 = 4320796#64) ?_ ?_
    · have inside : ∀ q ∈ [(r 4 - 776#64, 40), (r 4 - 4912#64, 4104)],
          ∃ s ∈ [below r, spills r], Part q s := by
        simpa using ⟨.inr (by region), .inl (by region)⟩
      refine ⟨now.stack (by region) inside old, now.still copied (by region) inside, by assumption,
        ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, by x_fact⟩
    clear now code' old index manager script slot1 slot3 slot2 copied
    rintro mid ⟨now, copied, code, ⟨index, manager, script, slot1, slot3⟩, slot2, slot4, ret⟩
    have old : Later (user p) mid mid := .refl
    have ⟨nonzero, live⟩ := now.live some
    x_heap (leads_delete (n := bytes.length) heaps) with q' out same keeps release
    rw [show r 4 + 18446744073709546704#64 = r 4 - 4912#64 from by bv_omega] at keeps release
    have block := now.last copied some release same
    have mine := now.owned (taken_part stackTaken (show Part (r 4 - 800#64, 736) _ by region))
    have ours := now.held.fresh.apart now.taken
    have frame : Copy mid out (r 4 - 800#64) (r 4 - 800#64) 736 := keeps_copy keeps mine (by
      simpa using ⟨by region, by region⟩)
    replace slot2 : readLE out (r 4 - 752#64) 8 = d + BitVec.ofNat 64 (bytes.length + 1) := by
      x_fact
    replace slot4 : readLE out (r 4 - 768#64) 8 = d := by x_fact
    have parked : Parked r b size out := ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
    obtain ⟨index, manager, script, slot1, slot3⟩ := parked
    have code' := code .contextualCheckBlock
    clear now copied frame
    x_run code' 1361
    refine growEnd stack stackTaken (by simpa using block) small ⟨code, index, manager, rfl, ?_, ?_,
      ?_, ?_⟩ ⟨script, ?_, ?_⟩ slot3 ?_ ?_ ?_ next
    all_goals x_fact

/-- One more byte of the vector. -/
theorem pushByte (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (space : ∃ k, H.room m (k + (bytes.length + 1))) (now : Numeral p H n r m bytes b cap u heap)
    (few : bytes.length ≤ 4) (u1 : u 1 = b + BitVec.ofNat 64 bytes.length)
    (u13 : u 13 = BitVec.ofNat 64 k) (u15 : u 15 = b + BitVec.ofNat 64 cap)
    (next : ∀ u g heap b cap,
      Numeral p H n r m (bytes ++ [UInt8.ofNat (k % 256)]) b cap u heap →
      u 1 = b + BitVec.ofNat 64 (bytes.length + 1) → u 13 = BitVec.ofNat 64 k →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1183#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1201#64, u, g, heap, fs⟩ post := by
  have fit := now.held.vector.fit
  rcases Nat.lt_or_ge bytes.length cap with left | full
  · exact pushStored host stack stackTaken now left u1 u13 u15 fun u g heap now u1 u13 =>
      next u g heap b cap now u1 u13
  obtain rfl : cap = bytes.length := by omega
  refine growStart stack stackTaken now u1 u13 u15
    fun u g heap size now more limit slot1 slot2 slot3 u13 u15 => ?_
  refine growStored host heaps stack stackTaken now more (by omega) space slot1 slot2 slot3 u13 u15
    fun u g heap d h0 h1 now desk blank slot1 slot3 u8 u1 u2 u13 u15 => ?_
  exact growMore host heaps stack stackTaken (by omega) now desk blank slot1 slot3 u8 u1 u2 u13 u15
    fun u g heap now u1 u13 => next u g heap d size now u1 u13

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
