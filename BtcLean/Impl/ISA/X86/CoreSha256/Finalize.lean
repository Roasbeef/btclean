import BtcLean.Impl.ISA.Core.ShaDigest
import BtcLean.Impl.ISA.X86.CoreSha256.Write

/-!
  # Core's CSHA256::Finalize on x86-64

  `Finalize` writes the padding and the length of the message to the object.
  Then it stores the chaining words at RSI with the most significant byte
  first.

  Checked claims:
  * `leads_finalize`: if the object represents a message, the 32 bytes at RSI
    are its SHA-256 hash.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Reflect (reverse reverse8)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Sha
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags}

private theorem byte_of (x : BitVec 64) (y : BitVec 32) (h : x.setWidth 8 = y.setWidth 8) :
    UInt8.ofBitVec (x.setWidth 8) = (UInt32.ofBitVec y).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt32.toBitVec_toUInt8]
  exact h

/-- Four bytes of a reversed word. -/
private theorem slice_four {out : Memory} {a : Word} {w : BitVec 32}
    (h : readLE out a 4 = (swap 32 w).setWidth 64) :
    slice out a 4 = Sha256.wordBytes (UInt32.ofBitVec w) := by
  have each : ∀ i : Fin 4, UInt8.ofBitVec (out (a + word i)) =
      UInt8.ofBitVec (((swap 32 w).setWidth 64 >>> (8 * i.val)).setWidth 8) := by
    intro i
    rw [← h]
    exact congrArg _ (readLE_byte out a (by decide) i.isLt).symm
  simp only [slice, each, List.ofFn_succ, List.ofFn_zero, Sha256.wordBytes]
  let byte (i : Nat) := UInt8.ofBitVec (((swap 32 w).setWidth 64 >>> i).setWidth 8)
  change [byte 0, byte 8, byte 16, byte 24] = _
  dsimp only [byte]
  rw [byte_of _ (w >>> 24), byte_of _ (w >>> 16), byte_of _ (w >>> 8), byte_of _ w]
  · rfl
  all_goals
    simp only [swap, swap32, Nat.reduceEqDiff, ↓reduceIte]
    bv_decide

/-- A word determines its bytes. -/
private theorem slice_words {out heap : Memory} {a b : Word}
    (h : readLE out a 8 = readLE heap b 8) : slice out a 8 = slice heap b 8 := by
  refine slice_congr fun i lt => ?_
  rw [← readLE_byte out a (by decide) lt, h, readLE_byte heap b (by decide) lt]

/-- Two definitions of the reversed word agree. -/
theorem swap_long (x : Word) : swap 64 x = reverse8 x := by
  simp only [swap, swap32, reverse8, reverse, ↓reduceIte]
  bv_decide

set_option maxRecDepth 65536 in
/-- `Finalize` stores the hash of the message at RSI. -/
theorem leads_finalize (prog : Program p fs m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1144#64, 1144)) (top : Shown (reads p) 8 (r 4, 8))
    (ctx : Owned (reads p) (writes p) 1 (r 7, 104)) (dst : Owned (writes p) (writes p) 1 (r 6, 32))
    (one : Apart (r 4 - 1144#64, 1152) (r 7, 104)) (two : Apart (r 4 - 1144#64, 1152) (r 6, 32))
    (gap : Apart (r 7, 104) (r 6, 32)) :
    Leads p lib ⟨coreAMD64Sha256FinalizeBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64Sha256FinalizeBase, r, f, m, fs⟩
        [(r 7, 104), (r 6, 32), (r 4 - 1144#64, 1144)] fun _ heap =>
          ∀ bytes, Buffered m (r 7) bytes → slice heap (r 6) 32 = Sha256.sha256 bytes) := by
  have code := prog.methods .finalize
  obtain ⟨guard, guardFixed⟩ := (⟨prog.guard, prog.guardFixed⟩ : _ ∧ _)
  have table : Shown (reads p) 1 (13148384#64, 64) := prog.table
  have tableFixed : Fixed (writes p) (13148384#64, 64) := prog.tableFixed
  have tableValue := prog.tableValue
  x_run code
  have most : (119#64 - readLE m (r 7 + 96#64) 8).toNat % 64 + 1 ≤ 64 := by omega
  generalize hl : (119#64 - readLE m (r 7 + 96#64) 8).toNat % 64 + 1 = l at most
  have size : (((119#64 - readLE m (r 7 + 96#64) 8).setWidth 32) &&& 63#32).setWidth 64 + 1#64 =
      BitVec.ofNat 64 l := by
    rw [masked, ← hl]
    bv_omega
  simp only [size]
  have zeros : Shown (reads p) 1 (13148384#64, l) := ⟨Nat.mod_one _, by dsimp only; region⟩
  x_call leads_write (n := l) ‹_› cover keep with q₁ heap₁ first ⟨_, one_⟩
  x_run code
  x_call leads_write (n := 8) ‹_› cover keep with q₂ heap₂ second ⟨_, two_⟩
  have padded : Taken m heap₂ (r 7) (padding (readLE m (r 7 + 96#64) 8).toNat) := by
    have start := (Taken.none m (r 7)).elsewhere (qs := [(r 4 - 1144#64, 1144)])
      (by region) (by region) |>.trans one_ |>.elsewhere (qs := [(r 4 - 1144#64, 1144)])
        (by region) (by region) |>.trans two_
    have length : slice (storeLE 8 heap₁ (r 4 + 18446744073709551568#64) 8698862#64)
        (r 4 + 18446744073709551576#64) 8 =
          Sha256.word64Bytes (UInt64.ofBitVec (readLE m (r 7 + 96#64) 8 <<< 3)) := by
      rw [← slice_reversed m (r 4 + 18446744073709551576#64), ← swap_long]
      refine slice_words ?_
      simp only [readMemory]
    rw [List.nil_append, length] at start
    rw [padding_parts, ← tableValue]
    refine cast (congrArg (fun a => Taken m heap₂ (r 7) (a ++ _)) ?_) start
    have rest := slice_add m padTable l (64 - l)
    rw [Nat.add_sub_of_le most] at rest
    refine (slice_changes (qs := [(r 4 - 1144#64, 1144)]) (m := m) ?_ ?_).trans ?_
    · region
    · region
    · refine Eq.trans ?_ (congrArg₂ List.take hl.symm rest.symm)
      rw [List.take_left' (slice_length _ _ _)]
  x_run code
  x_run code
  x_return
  intro bytes prior
  refine (slice_digest (m := heap₂) (ctx := r 7) fun i lt => ?_).trans ?_
  · have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [word, Nat.reduceMul, BitVec.add_zero] <;>
      refine slice_four ?_ <;> simp only [readMemory, BitVec.ushiftRight_zero, narrow_wide]
  · rw [padded.finish, prior.finish]
    rfl

end BtcLean.Impl.ISA.X86.CoreSha256
