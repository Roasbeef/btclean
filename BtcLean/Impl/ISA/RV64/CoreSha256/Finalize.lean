import BtcLean.Impl.ISA.RV64.CoreSha256.Write
import BtcLean.Impl.ISA.Core.ShaDigest

/-!
  # Core's CSHA256::Finalize on RV64

  `Finalize` writes the padding and the length of the message to the object.
  Then it stores the chaining words at A1 with the most significant byte
  first.

  Checked claims:
  * `leads_finalize`: if the object represents a message, the 32 bytes at A1
    are its SHA-256 hash.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Sha
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}

set_option maxRecDepth 65536 in
/-- The second part stores the chaining words. -/
private theorem digest (cover : lib.Covers (helpers p)) (guard : Shown p.readable 8 (cell, 8))
    (guardFixed : Fixed p.writable (cell, 8))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 1200#64, 1200))
    (ctx : Owned p.readable p.writable 8 (r 10, 104))
    (dst : Owned p.writable p.writable 1 (r 11, 32)) (one : Apart (r 2 - 1200#64, 1200) (r 10, 104))
    (two : Apart (r 2 - 1200#64, 1200) (r 11, 32)) (gap : Apart (r 10, 104) (r 11, 32))
    (prog : Program p cell heap) (u2 : u 2 = r 2 - 96#64) (u8 : u 8 = r 11) (u9 : u 9 = r 10)
    (u18 : u 18 = cell) (kept : Keeps [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] u r)
    (s1 : readLE heap (r 2 - 8#64) 8 = r 1) (s8 : readLE heap (r 2 - 16#64) 8 = r 8)
    (s9 : readLE heap (r 2 - 24#64) 8 = r 9) (s18 : readLE heap (r 2 - 32#64) 8 = r 18)
    (s19 : readLE heap (r 2 - 40#64) 8 = r 19)
    (copy : readLE heap (r 2 - 56#64) 8 = readLE m cell 8)
    (changes : Changes [(r 10, 104), (r 11, 32), (r 2 - 1200#64, 1200)] m heap) :
    Leads p lib ⟨coreRV64Sha256FinalizeBase + 90#64, u, heap⟩
      (Returned ⟨coreRV64Sha256FinalizeBase, r, m⟩
        [(r 10, 104), (r 11, 32), (r 2 - 1200#64, 1200)] fun _ out =>
          slice out (r 11) 32 = Sha256.stateBytes (chaining heap (r 10))) := by
  have code := prog.methods .finalize
  clear prog
  rv_run code
  rv_call leads_swap4 cover with q h c ⟨result, same⟩
  subst same
  rv_run code
  rv_call leads_swap4 cover with q h c ⟨result, same⟩
  subst same
  rv_run code
  rv_call leads_swap4 cover with q h c ⟨result, same⟩
  subst same
  rv_run code
  rv_call leads_swap4 cover with q h c ⟨result, same⟩
  subst same
  rv_run code
  rv_call leads_swap4 cover with q h c ⟨result, same⟩
  subst same
  rv_run code
  rv_call leads_swap4 cover with q h c ⟨result, same⟩
  subst same
  rv_run code
  rv_call leads_swap4 cover with q h c ⟨result, same⟩
  subst same
  rv_run code
  rv_call leads_swap4 cover with q h c ⟨result, same⟩
  subst same
  rv_run code
  rv_run code
  rv_return
  refine slice_digest fun i lt => ?_
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [word, Nat.reduceMul, BitVec.add_zero] <;>
    refine slice_swapped ?_ ?_ ?_ ?_ <;> simp only [readMemory]

set_option maxRecDepth 65536 in
/-- `Finalize` stores the hash of the message at A1. -/
theorem leads_finalize (prog : Program p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 1200#64, 1200))
    (ctx : Owned p.readable p.writable 8 (r 10, 104))
    (dst : Owned p.writable p.writable 1 (r 11, 32)) (one : Apart (r 2 - 1200#64, 1200) (r 10, 104))
    (two : Apart (r 2 - 1200#64, 1200) (r 11, 32)) (gap : Apart (r 10, 104) (r 11, 32)) :
    Leads p lib ⟨coreRV64Sha256FinalizeBase, r, m⟩
      (Returned ⟨coreRV64Sha256FinalizeBase, r, m⟩
        [(r 10, 104), (r 11, 32), (r 2 - 1200#64, 1200)] fun _ heap =>
          ∀ bytes, Buffered m (r 10) bytes → slice heap (r 11) 32 = Sha256.sha256 bytes) := by
  have code := prog.methods .finalize
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.slot, prog.slotFixed, prog.slotValue, prog.guard, prog.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  have table : Shown p.readable 1 (10165752#64, 64) := prog.table
  have tableFixed : Fixed p.writable (10165752#64, 64) := prog.tableFixed
  have tableValue := prog.tableValue
  rv_run code
  rv_call leads_swap8 cover with q h c ⟨result, same⟩
  subst same
  rv_run code
  rw [masked, ← BitVec.ofNat_add]
  have most : (119#64 - readLE m (r 10 + 96#64) 8).toNat % 64 + 1 ≤ 64 := by omega
  generalize hl : (119#64 - readLE m (r 10 + 96#64) 8).toNat % 64 + 1 = l at most
  have zeros : Shown p.readable 1 (10165752#64, l) := ⟨Nat.mod_one _, by dsimp only; region⟩
  rv_call leads_write (n := l) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
  rv_run code
  rv_call leads_write (n := 8) ‹_› cover keep with q₂ heap₂ second ⟨_, two_⟩
  have padded : Taken m heap₂ (r 10) (padding (readLE m (r 10 + 96#64) 8).toNat) := by
    have start := (Taken.none m (r 10)).elsewhere (qs := [(r 2 - 1200#64, 1200)])
      (by region) (by region) |>.trans one_ |>.trans two_
    rw [List.nil_append, slice_changes first (by region), slice_reversed] at start
    rw [padding_parts, ← tableValue]
    refine cast (congrArg (fun a => Taken m heap₂ (r 10) (a ++ _)) ?_) start
    have rest := slice_add m padTable l (64 - l)
    rw [Nat.add_sub_of_le most] at rest
    refine (slice_changes (qs := [(r 2 - 1200#64, 1200)]) (m := m) ?_ ?_).trans ?_
    · region
    · region
    · refine Eq.trans ?_ (congrArg₂ List.take hl.symm rest.symm)
      rw [List.take_left' (slice_length _ _ _)]
  refine (digest (m := m) (heap := heap₂) (u := q₂) cover guard guardFixed keep link stack ctx dst
    one two gap ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono fun t h =>
      ⟨h.toBack, h.changes, fun bytes prior => ?_⟩
  all_goals try rv_fact
  rw [h.out, padded.finish, prior.finish]
  rfl

end BtcLean.Impl.ISA.RV64.CoreSha256
