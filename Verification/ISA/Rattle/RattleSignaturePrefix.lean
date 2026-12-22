import RattleSignatureBounds

/-!
  # From the three btcd verification flags to the DER guards

  The measured x86-64 function tests bits 6, 7 and 11 in this order.
  With all three clear it branches directly to the nil-error epilogue.
  Otherwise it runs the length, tag and encoded-length checks.

  Checked claims:
  * Every choice of the BT flags reaches the same selected branch.
  * The complete prefix has the same exact cycle count, memory and
    observed register result in the two tested dialects.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The btcd flag word requests the signature encoding checks. -/
def checksHeader (bits : Word) : Bool :=
  bits.getLsbD 6 || bits.getLsbD 7 || bits.getLsbD 11

/-- Taking either of the first two branches skips the remaining tests. -/
def flagCycles (bits : Word) : Nat :=
  if bits.getLsbD 6 then 2 else if bits.getLsbD 7 then 4 else 6

/-- The first enabled flag enters the length checks. Clearing all three
reaches the nil-error epilogue without accessing the input bytes. -/
theorem signature_flags
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 25, r, f, m, fs⟩ (fun k t =>
      k = flagCycles (r 2) ∧
      t.pc = btcdAMD64CheckSignatureEncodingBase + (if checksHeader (r 2) then 47 else 1313) ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  rattle_block mapped
  cases bit6 : (r 2).getLsbD 6 with
  | true =>
    simp only [flagCycles, checksHeader, bit6, Bool.true_or, ↓reduceIte]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    rw [ite_eq_right (by simp)]
    rattle_block mapped
    cases bit7 : (r 2).getLsbD 7 with
    | true =>
      simp only [flagCycles, checksHeader, bit6, bit7, Bool.false_or, Bool.true_or, ↓reduceIte]
      exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      rw [ite_eq_right (by simp)]
      rattle_block mapped
      cases bit11 : (r 2).getLsbD 11 <;>
        simp only [flagCycles, checksHeader, bit6, bit7, bit11, Bool.false_or, Bool.not_false,
          Bool.not_true, ↓reduceIte] <;>
        exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The result of the flag gate and, when enabled, the four header
tests. The cycle count includes the gate itself. -/
def SignaturePrefix (n : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) :
    Prop :=
  if checksHeader (r 2) then
    ∃ j, k = flagCycles (r 2) + j ∧ HeaderResult n r m fs j t
  else
    k = flagCycles (r 2) ∧ t.pc = btcdAMD64CheckSignatureEncodingBase + 1313 ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = m

/-- With a represented input length, the pinned flag and header checks
need permissions only for bytes reached by preceding successful guards. -/
theorem signature_prefix {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (size : r 1 = word n) (small : n < 2 ^ 63)
    (tag : checksHeader (r 2) → 8 ≤ n → n ≤ 72 → UserSpan p.readable (r 3) 1)
    (length : checksHeader (r 2) → 8 ≤ n → n ≤ 72 → m (r 3) = 0x30 →
      UserSpan p.readable (r 3 + 1) 1) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 25, r, f, m, fs⟩ (SignaturePrefix n r m fs) := by
  apply (signature_flags mapped ex).thenRun
  rintro k ⟨pc, regs, flags, mem, base⟩ ⟨count, atPC, regsEq, fsEq, memEq⟩
  dsimp only at atPC regsEq fsEq memEq
  subst k pc regs base mem
  unfold SignaturePrefix
  cases enabled : checksHeader (r 2) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte]
    exact (signature_checked_header mapped ex size small (tag enabled) (length enabled)).mono
      fun j _ hit => ⟨j, rfl, hit⟩

#assert_axioms signature_flags
#assert_axioms signature_prefix

end BtcLean.Impl.ISA.X86.Rattle
