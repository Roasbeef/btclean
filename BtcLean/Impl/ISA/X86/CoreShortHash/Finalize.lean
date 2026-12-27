import BtcLean.Impl.ISA.Core.ShortHashWords
import BtcLean.Impl.ISA.X86.CoreSha256.Finalize
import BtcLean.Impl.ISA.X86.CoreShortHash.Write

/-!
  # Finalize of Core's SHA-1 and RIPEMD-160 on x86-64

  `Finalize` writes the padding and the length of the message to the object.
  Then it stores the chaining words at RSI. SHA-1 stores the most significant
  byte of a word first, RIPEMD-160 the least significant byte.

  Checked claims:
  * `leads_finalize`: if the object holds a message, the 20 bytes at RSI are its
    digest.
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Reflect (reverse reverse8)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (Holds Taken chaining slice_word slice_digest slice_counted
  padding_parts)
open BtcLean.Impl.ISA.Core.Sha (slice slice_add slice_changes slice_length)
open CoreSha256 (masked swap_long)
open Wide

variable {h : ShortHash} {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags}

/-- The four bytes of a stored word. -/
private theorem slice_four {out : Memory} {a : Word} {w : BitVec 32}
    (same : readLE out a 4 = (h.order w).setWidth 64) :
    slice out a 4 = h.bytes (UInt32.ofBitVec w) := by
  have next (i : Nat) : a + BitVec.ofNat 64 i + 0#64 = a + BitVec.ofNat 64 i := BitVec.add_zero _
  refine slice_word ?_ ?_ ?_ ?_ <;>
  · simp only [readLE, BitVec.add_zero, ShortHash.stored] at same ⊢
    generalize h.order w = x at same
    bv_decide

private theorem swap_short (x : BitVec 32) : swap 32 x = reverse x := by
  simp only [swap, swap32, reverse, Nat.reduceEqDiff, ↓reduceIte]
  bv_decide

/-- What the caller of `Finalize` establishes. -/
private structure FinalCall (p : Permissions) (m : Memory) (r : Nat → Word) : Prop where
  link : Canonical (readLE m (r 4) 8)
  df : Forward r
  stack : Owned (reads p) (writes p) 16 (r 4 - 264#64, 264)
  top : Shown (reads p) 8 (r 4, 8)
  ctx : Owned (reads p) (writes p) 1 (r 7, 96)
  dst : Owned (writes p) (writes p) 1 (r 6, 20)
  one : Apart (r 4 - 264#64, 272) (r 7, 96)
  two : Apart (r 4 - 264#64, 272) (r 6, 20)
  gap : Apart (r 7, 96) (r 6, 20)

/-- The return of `Finalize`. -/
private abbrev Final (h : ShortHash) (m heap : Memory) (r : Nat → Word) (f : Flags) (fs : Word) :
    State → Prop :=
  Returned saved ⟨Service.finalize.base h, r, f, m, fs⟩ [(r 7, 96), (r 6, 20),
    (r 4 - 264#64, 264)] fun _ out => slice out (r 6) 20 = h.unpack (chaining heap (r 7))

set_option maxRecDepth 65536 in
/-- `Finalize` of RIPEMD-160 stores the chaining words. -/
private theorem ripemd (guard : Shown (reads p) 8 (fs + 40#64, 8))
    (guardFixed : Fixed (writes p) (fs + 40#64, 8)) (call : FinalCall p m r)
    (prog : Program .ripemd160 p fs heap) (u4 : u 4 = r 4 - 40#64) (u3 : u 3 = r 7)
    (u5 : u 5 = r 6) (kept : Keeps [12, 13, 14, 15] u r) (df' : Forward u)
    (s5 : readLE heap (r 4 - 8#64) 8 = r 5) (s3 : readLE heap (r 4 - 16#64) 8 = r 3)
    (copy : readLE heap (r 4 - 32#64) 8 = readLE m (fs + 40#64) 8)
    (changes : Changes [(r 7, 96), (r 6, 20), (r 4 - 264#64, 264)] m heap) :
    Leads p lib ⟨Service.finalize.base .ripemd160 + 89#64, u, g, heap, fs⟩
      (Final .ripemd160 m heap r f fs) := by
  have code := prog.methods .finalize
  clear prog
  obtain ⟨link, df, stack, top, ctx, dst, one, two, gap⟩ := call
  simp only [Final, image, Service.base] at code ⊢
  x_run code
  x_run code
  x_return
  refine slice_digest fun i lt => ?_
  interval_cases i <;>
    simp only [word, Nat.reduceMul, BitVec.add_zero] <;>
    refine slice_four ?_ <;> simp only [readMemory, BitVec.ushiftRight_zero] <;> rfl

set_option maxRecDepth 65536 in
/-- `Finalize` of SHA-1 stores the reversed chaining words. -/
private theorem sha (guard : Shown (reads p) 8 (fs + 40#64, 8))
    (guardFixed : Fixed (writes p) (fs + 40#64, 8)) (call : FinalCall p m r)
    (prog : Program .sha1 p fs heap) (u4 : u 4 = r 4 - 40#64) (u3 : u 3 = r 7)
    (u5 : u 5 = r 6) (kept : Keeps [12, 13, 14, 15] u r) (df' : Forward u)
    (s5 : readLE heap (r 4 - 8#64) 8 = r 5) (s3 : readLE heap (r 4 - 16#64) 8 = r 3)
    (copy : readLE heap (r 4 - 32#64) 8 = readLE m (fs + 40#64) 8)
    (changes : Changes [(r 7, 96), (r 6, 20), (r 4 - 264#64, 264)] m heap) :
    Leads p lib ⟨Service.finalize.base .sha1 + 94#64, u, g, heap, fs⟩
      (Final .sha1 m heap r f fs) := by
  have code := prog.methods .finalize
  clear prog
  obtain ⟨link, df, stack, top, ctx, dst, one, two, gap⟩ := call
  simp only [Final, image, Service.base] at code ⊢
  x_run code
  x_run code
  x_return
  refine slice_digest fun i lt => ?_
  interval_cases i <;>
    simp only [word, Nat.reduceMul, BitVec.add_zero] <;>
    refine slice_four ?_ <;> simp only [readMemory, BitVec.ushiftRight_zero, narrow_wide] <;>
    exact congrArg _ (swap_short _)

/-- The two calls of `Write` add the padding. -/
private theorem padded {start mid two' out : Memory} {src at_ : Word} {l : Nat}
    (table : slice m src 64 = 0x80 :: List.replicate 63 0)
    (hl : (119#64 - readLE m (r 7 + 88#64) 8).toNat % 64 + 1 = l) (most : l ≤ 64)
    (kept : slice start src l = slice m src l)
    (count : readLE two' at_ 8 = h.counted (readLE m (r 7 + 88#64) 8 <<< 3))
    (none : Taken h m start (r 7) []) (one : Taken h start mid (r 7) (slice start src l))
    (gone : Taken h mid two' (r 7) []) (two : Taken h two' out (r 7) (slice two' at_ 8)) :
    Taken h m out (r 7) (h.padding (readLE m (r 7 + 88#64) 8).toNat) := by
  have all := ((none.trans one).trans gone).trans two
  rw [List.nil_append, List.append_nil, slice_counted count] at all
  rw [padding_parts, ← table]
  refine cast (congrArg (fun a => Taken h m out (r 7) (a ++ _)) (kept.trans ?_)) all
  have rest := slice_add m src l (64 - l)
  rw [Nat.add_sub_of_le most] at rest
  refine Eq.trans ?_ (congrArg₂ List.take hl.symm rest.symm)
  rw [List.take_left' (slice_length _ _ _)]

set_option maxRecDepth 65536 in
/-- `Finalize` stores the digest of the message at RSI. -/
theorem leads_finalize (prog : Program h p fs m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 264#64, 264)) (top : Shown (reads p) 8 (r 4, 8))
    (ctx : Owned (reads p) (writes p) 1 (r 7, 96)) (dst : Owned (writes p) (writes p) 1 (r 6, 20))
    (one : Apart (r 4 - 264#64, 272) (r 7, 96)) (two : Apart (r 4 - 264#64, 272) (r 6, 20))
    (gap : Apart (r 7, 96) (r 6, 20)) :
    Leads p lib ⟨Service.finalize.base h, r, f, m, fs⟩
      (Returned saved ⟨Service.finalize.base h, r, f, m, fs⟩
        [(r 7, 96), (r 6, 20), (r 4 - 264#64, 264)] fun _ heap =>
          ∀ msg, Holds h m (r 7) msg → slice heap (r 6) 20 = h.digest msg) := by
  have call : FinalCall p m r := ⟨link, df, stack, top, ctx, dst, one, two, gap⟩
  have code := prog.methods .finalize
  obtain ⟨guard, guardFixed⟩ := (⟨prog.guard, prog.guardFixed⟩ : _ ∧ _)
  have table := prog.table
  have tableFixed := prog.tableFixed
  have tableValue := prog.tableValue
  have most : (119#64 - readLE m (r 7 + 88#64) 8).toNat % 64 + 1 ≤ 64 := by omega
  have size : (((119#64 - readLE m (r 7 + 88#64) 8).setWidth 32) &&& 63#32).setWidth 64 + 1#64 =
      BitVec.ofNat 64 ((119#64 - readLE m (r 7 + 88#64) 8).toNat % 64 + 1) := by
    rw [masked]
    bv_omega
  cases h
  · simp only [image, Service.base, padTable] at code table tableFixed tableValue ⊢
    x_run code
    simp only [size]
    generalize hl : (119#64 - readLE m (r 7 + 88#64) 8).toNat % 64 + 1 = l at most
    have zeros : Shown (reads p) 1 (13147936#64, l) := ⟨Nat.mod_one _, by dsimp only; region⟩
    rename Program _ _ _ _ => ready
    x_call leads_write (n := l) ready keep with q₁ heap₁ first ⟨_, one_⟩
    x_run code
    rename Program _ _ _ _ => ready
    x_call leads_write (n := 8) ready keep with q₂ heap₂ second ⟨_, two_⟩
    have all := padded tableValue hl most (slice_changes (qs := [(r 4 - 264#64, 264)]) ?_ ?_) ?_
      ((Taken.none .ripemd160 m (r 7)).elsewhere (qs := [(r 4 - 264#64, 264)]) ?_ ?_) one_
      ((Taken.none .ripemd160 heap₁ (r 7)).elsewhere (qs := [(r 4 - 264#64, 264)]) ?_ ?_) two_
    · refine (ripemd (m := m) (heap := heap₂) (u := q₂) guard guardFixed call ‹_› ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_).mono fun t h => ⟨h.pc, h.top, h.kept, h.tls, h.direction, h.changes,
          fun bytes prior => ?_⟩
      all_goals try x_fact
      rw [h.out, all.digest prior]
    · region
    · region
    · simp only [readMemory, ShortHash.counted, id]
    · region
    · region
    · region
    · region
  · simp only [image, Service.base, padTable] at code table tableFixed tableValue ⊢
    x_run code
    simp only [size]
    generalize hl : (119#64 - readLE m (r 7 + 88#64) 8).toNat % 64 + 1 = l at most
    have zeros : Shown (reads p) 1 (13148032#64, l) := ⟨Nat.mod_one _, by dsimp only; region⟩
    rename Program _ _ _ _ => ready
    x_call leads_write (n := l) ready keep with q₁ heap₁ first ⟨_, one_⟩
    x_run code
    rename Program _ _ _ _ => ready
    x_call leads_write (n := 8) ready keep with q₂ heap₂ second ⟨_, two_⟩
    have all := padded tableValue hl most (slice_changes (qs := [(r 4 - 264#64, 264)]) ?_ ?_) ?_
      ((Taken.none .sha1 m (r 7)).elsewhere (qs := [(r 4 - 264#64, 264)]) ?_ ?_) one_
      ((Taken.none .sha1 heap₁ (r 7)).elsewhere (qs := [(r 4 - 264#64, 264)]) ?_ ?_) two_
    · refine (sha (m := m) (heap := heap₂) (u := q₂) guard guardFixed call ‹_› ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_).mono fun t h => ⟨h.pc, h.top, h.kept, h.tls, h.direction, h.changes,
          fun bytes prior => ?_⟩
      all_goals try x_fact
      rw [h.out, all.digest prior]
    · region
    · region
    · simp only [readMemory, ShortHash.counted, swap_long]
    · region
    · region
    · region
    · region

end BtcLean.Impl.ISA.X86.CoreShortHash
