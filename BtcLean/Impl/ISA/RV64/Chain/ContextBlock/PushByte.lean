import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Growing
import BtcLean.Impl.ISA.RV64.Chain.MoveLibrary
import BtcLean.Impl.ISA.RV64.Chain.VectorPush

/-!
  # One more byte of the height in ContextualCheckBlock of Core on RV64

  The compiler inlined `std::vector::push_back`.

  Checked claims:
  * `pushStored`: the block of the vector has room for the byte.
  * `growStart`: the function computes the size of a new block.
  * `growEnd`: the function stores the pointers of the new block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u v : Nat → Word} {cell b : Word} {n k cap : Nat} {bytes : List UInt8} {post : State → Prop}

/-- The low byte of a number. -/
theorem low_byte (k : Nat) :
    BitVec.ofNat 64 k &&& 255#64 = (UInt8.ofNat (k % 256)).toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_ofNat']
  omega

set_option maxRecDepth 65536 in
/-- The block has room for the byte. -/
theorem pushStored (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (now : Numeral p lib H cell n r v m bytes b cap u heap) (left : bytes.length < cap)
    (u22 : u 22 = BitVec.ofNat 64 k) (u23 : u 23 = b + BitVec.ofNat 64 cap)
    (next : ∀ u heap, Numeral p lib H cell n r v m (bytes ++ [UInt8.ofNat (k % 256)]) b cap u heap →
      u 22 = BitVec.ofNat 64 k →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1082#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1092#64, u, heap⟩ post := by
  obtain ⟨host, code, held, few, limit, script, u2, u8, u25, kept⟩ := now
  have ⟨vector, fresh, since, same⟩ := held
  have ⟨first, last, edge, fit, small, wrap, own, live, text⟩ := vector
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have gap := fresh.apart stackTaken
  have place := owned_slice own (o := bytes.length) (k := 1) (by omega)
  have part : Part (b + BitVec.ofNat 64 bytes.length, 1) (b, cap) := part_slice (by omega)
  have gap' := gap.mono part
  have old : Later p heap heap := .refl
  rv_run code'
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · exfalso
    clear * - yes left few
    bv_omega
  rv_run code' 1082
  have low : (BitVec.ofNat 64 k &&& 255#64) = (UInt8.ofNat (k % 256)).toBitVec.setWidth 64 :=
    low_byte k
  refine leads_pause (known := fun fin => Host p lib cell fin ∧
    Linked p CoreBlockRV64.image fin ∧ Later p heap fin ∧
    HeldVector p H (room r) (r 2 - 720#64) m bytes.length (bytes ++ [UInt8.ofNat (k % 256)]) b cap
      fin ∧ readLE fin (r 2 - 800#64) 8 = 9223372036854775807#64 ∧
      readLE fin (r 2 - 476#64) 4 = 0#64)
    ⟨by assumption, by assumption, by assumption, ?_, by rv_fact, by rv_fact⟩ ?_
  · refine held.pushed (taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region))
      (by region) left (by region) ?_
      (read_one ?_ low) (by assumption)
    · rv_fact
      rw [word, BitVec.ofNat_add]
    · rv_fact
      rw [low]
      simp
  · rintro fin ⟨host, code, _, held, limit, script⟩
    refine next _ _ ⟨host, code, ?_, few, limit, script, ?_, ?_, ?_, ?_⟩ ?_
    · rw [List.length_append]
      exact { held with since := held.since.less (Nat.le_add_right _ _) }
    case refine_5 => rv_keeps
    case refine_4 =>
      rv_fact
      rw [List.length_append, BitVec.ofNat_add]
      rfl
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function computes the size of the new block. -/
theorem growStart (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (now : Numeral p lib H cell n r v m bytes b bytes.length u heap)
    (u22 : u 22 = BitVec.ofNat 64 k) (u23 : u 23 = b + BitVec.ofNat 64 bytes.length)
    (next : ∀ u heap size, Growing p lib H cell n size r v m bytes (UInt8.ofNat (k % 256))
        (BitVec.ofNat 64 k) b bytes.length u heap → bytes.length < size →
      size ≤ max 1 (2 * bytes.length) →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1130#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1092#64, u, heap⟩ post := by
  obtain ⟨host, code, held, few, limit, script, u2, u8, u25, kept⟩ := now
  have ⟨vector, fresh, since, same⟩ := held
  have ⟨first, last, edge, fit, small, wrap, own, live, text⟩ := vector
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have gap := fresh.apart stackTaken
  have low := low_byte k
  have old : Later p heap heap := .refl
  rv_run code' 1130
  rv_run code' 1130
  rw [add_sub_cancel_word]
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · exfalso
    clear * - yes few
    bv_omega
  refine leads_pause (known := fun fin => Changes [(r 2 - 792#64, 8)] heap fin ∧
    Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p heap fin ∧
    readLE fin (r 2 - 792#64) 8 = b ∧ readLE fin (r 2 - 800#64) 8 = 9223372036854775807#64 ∧
      readLE fin (r 2 - 476#64) 4 = 0#64)
    ⟨by region, by assumption, by assumption, by assumption, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨stores, host, code, old, start, limit, script⟩
  have held : HeldVector p H (room r) (r 2 - 720#64) m bytes.length bytes b bytes.length fin :=
    held.after (.changes stores (by
      simpa using since.owned (taken_part stackTaken (show Part (r 2 - 792#64, 8) _ by region))))
      old (taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)) (by region)
      (by simp) (by simpa using .inl ⟨by region, by region⟩)
  have code' := code .contextualCheckBlock
  rv_run code' 1130
  refine leads_branch (fun none => ?_) fun some => ?_
  · have none : bytes.length = 0 := ofNat_zero (by omega) none
    refine next _ fin 1 ⟨host, code, held, limit, start, script, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      (by omega) (by omega)
    case refine_8 => rv_keeps
    case refine_5 => rw [← low]; rv_fact
    all_goals rv_fact
  · have some : bytes.length ≠ 0 := fun none => some (by rw [none])
    have twice : BitVec.ofNat 64 bytes.length <<< 1 = BitVec.ofNat 64 (2 * bytes.length) := by
      clear * - few
      bv_omega
    rv_run code' 1130
    rw [twice]
    refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    swap
    · clear * - few
      bv_omega
    rv_run code' 1130
    refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    swap
    · clear * - few
      bv_omega
    refine next _ fin (2 * bytes.length) ⟨host, code, held, limit, start, script, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩ (by omega) (by omega)
    case refine_8 => rv_keeps
    case refine_5 => rw [← low]; rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function stores the pointers of the new block. -/
theorem growEnd {h0 h1 h2 : Memory} {size : Nat} {x : UInt8} {rest d : Word}
    {R : List (Word × Nat)} (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (held : HeldVector p H (room r) (r 2 - 720#64) m bytes.length bytes b cap h0)
    (grant : H.Grant [(r 2 - 4896#64, 4096)] h0 h1 size d) (more : bytes.length < size)
    (small : size ≤ 8) (inner : ∀ q ∈ R, Part q (room r)) (stores : Changes ((d, size) :: R) h1 h2)
    (copied : Copy h0 h2 d b bytes.length) (byte : h2 (d + word bytes.length) = x.toBitVec)
    (back : (cap = 0 ∧ heap = h2) ∨ 0 < cap ∧ H.Release [(r 2 - 4896#64, 4096)] h2 heap b cap)
    (host : Host p lib cell heap) (code : Linked p CoreBlockRV64.image heap)
    (later : Later p h0 heap) (limit : readLE heap (r 2 - 800#64) 8 = 9223372036854775807#64)
    (script : readLE heap (r 2 - 476#64) 4 = 0#64) (u2 : u 2 = r 2 - 800#64)
    (u8 : u 8 = BitVec.ofNat 64 n) (u15 : u 15 = d) (u22 : u 22 = rest)
    (u25 : u 25 = d + BitVec.ofNat 64 (bytes.length + 1)) (u26 : u 26 = BitVec.ofNat 64 size)
    (kept : Keeps steady u v)
    (next : ∀ u heap, Numeral p lib H cell n r v m (bytes ++ [x]) d size u heap → u 22 = rest →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1082#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1168#64, u, heap⟩ post := by
  have own : Owned p.readable p.writable 1 (d, size) :=
    ⟨⟨by simp [Nat.mod_one], ⟨grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).1⟩⟩,
      ⟨grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).2⟩⟩
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  rv_run code' 1082
  refine leads_pause (known := fun fin => Changes [(r 2 - 720#64, 24)] heap fin ∧
    Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p h0 fin ∧
    readLE fin (r 2 - 720#64) 8 = d ∧ readLE fin (r 2 - 712#64) 8 =
      d + BitVec.ofNat 64 (bytes.length + 1) ∧ readLE fin (r 2 - 704#64) 8 =
        BitVec.ofNat 64 size + d ∧ readLE fin (r 2 - 800#64) 8 = 9223372036854775807#64 ∧
      readLE fin (r 2 - 476#64) 4 = 0#64)
    ⟨by region, by assumption, by assumption, by assumption, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨pointers, host, code, later, one, two, three, limit, script⟩
  have grown := held.grown (taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region))
    (by region) (by region) inner grant more (by omega) own stores copied byte back pointers one
    (by rw [← two]; congr 1; bv_omega) (by
      rw [word, BitVec.add_comm d, ← three]; congr 1; bv_omega) later
  refine next _ fin ⟨host, code, ?_, small, limit, script, ?_, ?_, ?_, ?_⟩ ?_
  · rwa [List.length_append]
  · rv_fact
  · rv_fact
  · rw [List.length_append, List.length_singleton]
    rv_fact
  · rv_keeps
  · rv_fact

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
