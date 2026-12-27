import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.HeightBytes
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Numeral
import BtcLean.Impl.ISA.X86.Chain.Numbers

/-!
  # One more byte of the height in ContextualCheckBlock of Core on x86-64

  The compiler inlined `std::vector::push_back`.

  Checked claims:
  * `Desk.keep`, `Desk.other`: the frame survives changes of other registers and bytes.
  * `pushStored`: the block of the vector has room for the byte.
  * `nextByte`: the function drops the low byte of the number.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector Later changes_parts ofNat_zero owned_slice part_slice
  read_one taken_part)
open BtcLean.Impl.ISA.RV64.Chain.ContextBlock (shift_eight)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {n k cap : Nat} {bytes : List UInt8}
  {post : State → Prop}

/-- The low byte of a number. -/
theorem low_eight (k : Nat) : ((BitVec.ofNat 64 k).setWidth 8).setWidth 64 =
    (UInt8.ofNat (k % 256)).toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    UInt8.toNat_toBitVec, UInt8.toNat_ofNat']
  omega

/-- The vector may cost more requests. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.HeldVector.less {p : Permissions}
    {H : Heap (RV64.CoreSpend.Data p)} {S : Word × Nat} {a b : Word} {c d cap : Nat}
    {m heap : Memory} {bytes : List UInt8}
    (held : HeldVector p H S a m c bytes b cap heap) (le : c ≤ d) :
    HeldVector p H S a m d bytes b cap heap := { held with since := held.since.less le }

/-- The registers do not depend on RBX. -/
theorem Desk.keep {l : List Nat} {q : Nat → Word} (desk : Desk p r u heap) (keeps : Keeps l q u)
    (all : ∀ j ∈ [4, 5, 12, 48], j ∈ l) : Desk p r q heap := by
  obtain ⟨code, index, manager, u4, u5, u12, df⟩ := desk
  refine ⟨code, index, manager, (keeps 4 (all 4 (by simp))).trans u4,
    (keeps 5 (all 5 (by simp))).trans u5, (keeps 12 (all 12 (by simp))).trans u12, ?_⟩
  unfold Forward
  rw [keeps 48 (all 48 (by simp))]
  exact df

/-- The function changes temporary values on its stack. -/
theorem Numeral.store {S : List (Word × Nat)} {fin : Memory}
    (now : Numeral p H n r m bytes b cap u heap) (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stores : Changes S heap fin)
    (inside : ∀ q ∈ S, Part q (r 4 - 776#64, 32) ∨ Part q (r 4 - 17544#64, 16736))
    (later : Later (user p) heap fin) : Numeral p H n r m bytes b cap u fin := by
  have ⟨⟨code, index, manager, u4, u5, u12, df⟩, held, few, script, u3, u14⟩ := now
  have slots : Changes [(r 4 - 776#64, 32), (r 4 - 17544#64, 16736)] heap fin :=
    changes_parts stores (by simpa using inside)
  have taken := taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region)
  have one := taken_part stackTaken (show Part (r 4 - 776#64, 32) _ by region)
  have two := taken_part stackTaken (show Part (r 4 - 17544#64, 16736) _ by region)
  refine ⟨⟨code.frozen later, by x_fact, by x_fact, u4, u5, u12, df⟩, ?_, few, by x_fact, u3, u14⟩
  exact held.after (k := 0)
    (.changes slots (by simpa using ⟨held.since.owned one, held.since.owned two⟩)) later taken
    (by region) (by simp) (by
      simpa using ⟨.inl ⟨by region, by region⟩, .inl ⟨by region, by region⟩⟩)

/-- The number does not depend on the other registers. -/
theorem Numeral.keep {l : List Nat} {q : Nat → Word} (now : Numeral p H n r m bytes b cap u heap)
    (keeps : Keeps l q u) (all : ∀ j ∈ [3, 4, 5, 12, 14, 48], j ∈ l) :
    Numeral p H n r m bytes b cap q heap :=
  { now with
    desk := now.desk.keep keeps fun j mem => all j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega)
    u3 := (keeps 3 (all 3 (by simp))).trans now.u3
    u14 := (keeps 14 (all 14 (by simp))).trans now.u14 }

/-- The end of the block. -/
theorem Numeral.edge (now : Numeral p H n r m bytes b cap u heap) :
    readLE heap (r 4 - 664#64) 8 = b + BitVec.ofNat 64 cap := by
  rw [← now.held.vector.edge]
  congr 1
  bv_omega

set_option maxRecDepth 65536 in
/-- The block has room for the byte. -/
theorem pushStored (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (now : Numeral p H n r m bytes b cap u heap) (left : bytes.length < cap)
    (u1 : u 1 = b + BitVec.ofNat 64 bytes.length) (u13 : u 13 = BitVec.ofNat 64 k)
    (u15 : u 15 = b + BitVec.ofNat 64 cap)
    (next : ∀ u g heap, Numeral p H n r m (bytes ++ [UInt8.ofNat (k % 256)]) b cap u heap →
      u 1 = b + BitVec.ofNat 64 (bytes.length + 1) → u 13 = BitVec.ofNat 64 k →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1183#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1201#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨_, _, _, u4, u5, u12, df⟩ := now.desk
  have ⟨u3, u14⟩ := And.intro now.u3 now.u14
  have code' := now.desk.code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  x_run code' 1206
  refine leads_pause (known := fun fin => Numeral p H n r m bytes b cap u fin)
    (now.store stackTaken (S := [(r 4 - 776#64, 1)]) (by region)
      (by simpa using .inl (by region)) old) ?_
  clear now code' old
  rintro heap now
  have ⟨⟨code, index, manager, _, _, _, _⟩, held, few, script, _, _⟩ := now
  have ⟨vector, fresh, since, same⟩ := held
  have ⟨first, last, edge, fit, small, wrap, own, live, text⟩ := vector
  have code' := code .contextualCheckBlock
  have gap := fresh.apart stackTaken
  have place : Owned (reads p) (writes p) 1 (b + BitVec.ofNat 64 bytes.length, 1) :=
    owned_slice own (o := bytes.length) (k := 1) (by omega)
  have part : Part (b + BitVec.ofNat 64 bytes.length, 1) (b, cap) := part_slice (by omega)
  have gap' := gap.mono part
  have old : Later (user p) heap heap := .refl
  have other : b + BitVec.ofNat 64 bytes.length ≠ b + BitVec.ofNat 64 cap := by
    clear * - left few
    bv_omega
  have low := low_eight k
  x_run code' 1183
  refine leads_branch (fun yes => absurd yes other) fun _ => ?_
  x_run code' 1183
  refine leads_pause (known := fun fin => Numeral p H n r m (bytes ++ [UInt8.ofNat (k % 256)])
    b cap u fin)
    ⟨⟨by assumption, by x_fact, by x_fact, u4, u5, u12, df⟩, ?_, few, by x_fact, u3, u14⟩ ?_
  · rw [List.length_append]
    refine .less (HeldVector.pushed held
      (taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region)) (by region) left
      (by region) ?_ (read_one ?_ low) (by assumption)) (Nat.le_add_right _ _)
    · x_fact
      rw [word, BitVec.ofNat_add]
    · x_fact
      rw [low]
      simp
  · rintro fin now
    refine next _ _ _ (now.keep (l := [3, 4, 5, 12, 14, 48]) ?_ (by decide)) ?_ ?_
    · x_keeps
    · x_fact
      rw [BitVec.ofNat_add]
    · x_fact

/-- The function drops the low byte. -/
theorem nextByte (now : Numeral p H n r m bytes b cap u heap)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (u13 : u 13 = BitVec.ofNat 64 k) (small : k < 2 ^ 64)
    (stop : ∀ u' g, k / 256 = 0 → Numeral p H n r m bytes b cap u' heap → u' 1 = u 1 →
      u' 13 = 0#64 →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1991#64, u', g, heap, fs⟩ post)
    (go : ∀ u' g, k / 256 ≠ 0 → Numeral p H n r m bytes b cap u' heap → u' 1 = u 1 →
      u' 13 = BitVec.ofNat 64 (k / 256) → u' 15 = b + BitVec.ofNat 64 cap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1201#64, u', g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1183#64, u, g, heap, fs⟩ post := by
  have ⟨_, _, _, u4, u5, u12, df⟩ := now.desk
  have edge := now.edge
  have code' := now.desk.code .contextualCheckBlock
  have shift := shift_eight small
  x_run code' 1991 1201
  rw [shift]
  refine leads_branch (fun zero => ?_) fun some => ?_
  · refine stop _ _ (ofNat_zero (by omega) zero)
      (now.keep (l := [3, 4, 5, 12, 14, 48]) ?_ (by decide)) ?_ ?_
    · x_keeps
    all_goals x_fact
  · x_run code' 1201
    refine go _ _ (fun zero => some (by rw [zero]))
      (now.keep (l := [3, 4, 5, 12, 14, 48]) ?_ (by decide)) ?_ ?_ ?_
    · x_keeps
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
