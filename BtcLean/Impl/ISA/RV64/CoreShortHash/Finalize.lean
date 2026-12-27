import BtcLean.Impl.ISA.Core.ShortHashWords
import BtcLean.Impl.ISA.RV64.CoreShortHash.Write

/-!
  # Finalize of Core's SHA-1 and RIPEMD-160 on RV64

  `Finalize` writes the padding and the length of the message to the object.
  Then it stores the chaining words at A1. SHA-1 stores the most significant
  byte of a word first, RIPEMD-160 the least significant byte.

  Checked claims:
  * `leads_finalize`: if the object holds a message, the 20 bytes at A1 are its
    digest.
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (Holds Taken chaining slice_word slice_digest slice_counted
  padding_parts)
open BtcLean.Impl.ISA.Core.Sha (slice slice_add slice_changes slice_length)
open CoreSha256 (helpers leads_swap4 leads_swap8 masked)
open Wide

variable {h : ShortHash} {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory}
  {r u : Nat → Word}

/-- What the caller of `Finalize` establishes. -/
private structure FinalCall (p : Permissions) (r : Nat → Word) : Prop where
  link : (r 1).toNat % 2 = 0
  stack : Owned p.readable p.writable 16 (r 2 - 1200#64, 1200)
  ctx : Owned p.readable p.writable 8 (r 10, 96)
  dst : Owned p.writable p.writable 1 (r 11, 20)
  one : Apart (r 2 - 1200#64, 1200) (r 10, 96)
  two : Apart (r 2 - 1200#64, 1200) (r 11, 20)
  gap : Apart (r 10, 96) (r 11, 20)

/-- The return of `Finalize`. -/
private abbrev Final (h : ShortHash) (m heap : Memory) (r : Nat → Word) : State → Prop :=
  Returned ⟨Service.finalize.base h, r, m⟩ [(r 10, 96), (r 11, 20), (r 2 - 1200#64, 1200)]
    fun _ out => slice out (r 11) 20 = h.unpack (chaining heap (r 10))

set_option maxRecDepth 65536 in
/-- `Finalize` of RIPEMD-160 stores the chaining words. -/
private theorem ripemd (guard : Shown p.readable 8 (cell, 8))
    (guardFixed : Fixed p.writable (cell, 8)) (call : FinalCall p r)
    (prog : Program .ripemd160 p cell heap) (u2 : u 2 = r 2 - 96#64) (u8 : u 8 = r 11)
    (u9 : u 9 = r 10) (u18 : u 18 = cell)
    (kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r)
    (s1 : readLE heap (r 2 - 8#64) 8 = r 1) (s8 : readLE heap (r 2 - 16#64) 8 = r 8)
    (s9 : readLE heap (r 2 - 24#64) 8 = r 9) (s18 : readLE heap (r 2 - 32#64) 8 = r 18)
    (copy : readLE heap (r 2 - 40#64) 8 = readLE m cell 8)
    (changes : Changes [(r 10, 96), (r 11, 20), (r 2 - 1200#64, 1200)] m heap) :
    Leads p lib ⟨Service.finalize.base .ripemd160 + 72#64, u, heap⟩
      (Final .ripemd160 m heap r) := by
  have code := prog.methods .finalize
  clear prog
  obtain ⟨link, stack, ctx, dst, one, two, gap⟩ := call
  simp only [Final, image, Service.base, Service.code] at code ⊢
  rv_run code
  rv_run code
  rv_return
  refine slice_digest fun i lt => ?_
  interval_cases i <;>
    simp only [word, Nat.reduceMul, BitVec.add_zero] <;>
    refine slice_word ?_ ?_ ?_ ?_ <;> simp only [readMemory] <;> rfl

set_option maxRecDepth 65536 in
/-- `Finalize` of SHA-1 stores the reversed chaining words. -/
private theorem sha (cover : lib.Covers (helpers p)) (guard : Shown p.readable 8 (cell, 8))
    (guardFixed : Fixed p.writable (cell, 8))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : FinalCall p r)
    (prog : Program .sha1 p cell heap) (u2 : u 2 = r 2 - 96#64) (u8 : u 8 = r 11)
    (u9 : u 9 = r 10) (u18 : u 18 = cell)
    (kept : Keeps [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] u r)
    (s1 : readLE heap (r 2 - 8#64) 8 = r 1) (s8 : readLE heap (r 2 - 16#64) 8 = r 8)
    (s9 : readLE heap (r 2 - 24#64) 8 = r 9) (s18 : readLE heap (r 2 - 32#64) 8 = r 18)
    (s19 : readLE heap (r 2 - 40#64) 8 = r 19)
    (copy : readLE heap (r 2 - 56#64) 8 = readLE m cell 8)
    (changes : Changes [(r 10, 96), (r 11, 20), (r 2 - 1200#64, 1200)] m heap) :
    Leads p lib ⟨Service.finalize.base .sha1 + 90#64, u, heap⟩ (Final .sha1 m heap r) := by
  have code := prog.methods .finalize
  clear prog
  obtain ⟨link, stack, ctx, dst, one, two, gap⟩ := call
  simp only [Final, image, Service.base, Service.code] at code ⊢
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
  interval_cases i <;>
    simp only [word, Nat.reduceMul, BitVec.add_zero] <;>
    refine slice_word ?_ ?_ ?_ ?_ <;> simp only [readMemory] <;> rfl

/-- The two calls of `Write` add the padding. -/
private theorem padded {mid out : Memory} {src at_ : Word} {l : Nat}
    (table : slice m src 64 = 0x80 :: List.replicate 63 0)
    (hl : (119#64 - readLE m (r 10 + 88#64) 8).toNat % 64 + 1 = l) (most : l ≤ 64)
    (kept : slice heap src l = slice m src l)
    (count : readLE mid at_ 8 = h.counted (readLE m (r 10 + 88#64) 8 <<< 3))
    (start : Taken h m heap (r 10) []) (one : Taken h heap mid (r 10) (slice heap src l))
    (two : Taken h mid out (r 10) (slice mid at_ 8)) :
    Taken h m out (r 10) (h.padding (readLE m (r 10 + 88#64) 8).toNat) := by
  have all := (start.trans one).trans two
  rw [List.nil_append, slice_counted count] at all
  rw [padding_parts, ← table]
  refine cast (congrArg (fun a => Taken h m out (r 10) (a ++ _)) (kept.trans ?_)) all
  have rest := slice_add m src l (64 - l)
  rw [Nat.add_sub_of_le most] at rest
  refine Eq.trans ?_ (congrArg₂ List.take hl.symm rest.symm)
  rw [List.take_left' (slice_length _ _ _)]

set_option maxRecDepth 65536 in
/-- `Finalize` stores the digest of the message at A1. -/
theorem leads_finalize (prog : Program h p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 1200#64, 1200))
    (ctx : Owned p.readable p.writable 8 (r 10, 96))
    (dst : Owned p.writable p.writable 1 (r 11, 20)) (one : Apart (r 2 - 1200#64, 1200) (r 10, 96))
    (two : Apart (r 2 - 1200#64, 1200) (r 11, 20)) (gap : Apart (r 10, 96) (r 11, 20)) :
    Leads p lib ⟨Service.finalize.base h, r, m⟩
      (Returned ⟨Service.finalize.base h, r, m⟩
        [(r 10, 96), (r 11, 20), (r 2 - 1200#64, 1200)] fun _ heap =>
          ∀ msg, Holds h m (r 10) msg → slice heap (r 11) 20 = h.digest msg) := by
  have call : FinalCall p r := ⟨link, stack, ctx, dst, one, two, gap⟩
  have code := prog.methods .finalize
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.common.slot, prog.common.slotFixed, prog.common.slotValue, prog.common.guard,
      prog.common.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  have table := prog.table
  have tableFixed := prog.tableFixed
  have tableValue := prog.tableValue
  have most : (119#64 - readLE m (r 10 + 88#64) 8).toNat % 64 + 1 ≤ 64 := by omega
  cases h
  · simp only [image, Service.base, Service.code, padTable] at code table tableFixed tableValue ⊢
    rv_run code
    rw [masked, ← BitVec.ofNat_add]
    generalize hl : (119#64 - readLE m (r 10 + 88#64) 8).toNat % 64 + 1 = l at most
    have zeros : Shown p.readable 1 (10164240#64, l) := ⟨Nat.mod_one _, by dsimp only; region⟩
    rename Program _ _ _ _ => ready
    rv_call leads_write (n := l) ready cover keep with q₁ heap₁ first ⟨_, one_⟩
    rv_run code
    rename Program _ _ _ _ => ready
    rv_call leads_write (n := 8) ready cover keep with q₂ heap₂ second ⟨_, two_⟩
    have all := padded tableValue hl most (slice_changes (qs := [(r 2 - 1200#64, 1200)]) ?_ ?_) ?_
      ((Taken.none .ripemd160 m (r 10)).elsewhere (qs := [(r 2 - 1200#64, 1200)]) ?_ ?_) one_ two_
    · refine (ripemd (m := m) (heap := heap₂) (u := q₂) guard guardFixed call ‹_› ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_).mono fun t h => ⟨h.toBack, h.changes, fun bytes prior => ?_⟩
      all_goals try rv_fact
      rw [h.out, all.digest prior]
    · region
    · region
    · simp only [readMemory, ShortHash.counted, id]
    · region
    · region
  · simp only [image, Service.base, Service.code, padTable] at code table tableFixed tableValue ⊢
    rv_run code
    rv_call leads_swap8 cover with q h c ⟨result, same⟩
    subst same
    rv_run code
    rw [masked, ← BitVec.ofNat_add]
    generalize hl : (119#64 - readLE m (r 10 + 88#64) 8).toNat % 64 + 1 = l at most
    have zeros : Shown p.readable 1 (10164304#64, l) := ⟨Nat.mod_one _, by dsimp only; region⟩
    rename Program _ _ _ _ => ready
    rv_call leads_write (n := l) ready cover keep with q₁ heap₁ first ⟨_, one_⟩
    rv_run code
    rename Program _ _ _ _ => ready
    rv_call leads_write (n := 8) ready cover keep with q₂ heap₂ second ⟨_, two_⟩
    have all := padded tableValue hl most (slice_changes (qs := [(r 2 - 1200#64, 1200)]) ?_ ?_) ?_
      ((Taken.none .sha1 m (r 10)).elsewhere (qs := [(r 2 - 1200#64, 1200)]) ?_ ?_) one_ two_
    · refine (sha (m := m) (heap := heap₂) (u := q₂) cover guard guardFixed keep call ‹_› ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono fun t h => ⟨h.toBack, h.changes, fun bytes prior => ?_⟩
      all_goals try rv_fact
      rw [h.out, all.digest prior]
    · region
    · region
    · simp only [readMemory, ShortHash.counted]
    · region
    · region

end BtcLean.Impl.ISA.RV64.CoreShortHash
