import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.CopyLoop
import BtcLean.Impl.ISA.RV64.Chain.ScriptCopy.Copied
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.TempScript

/-!
  # The copy of a short script in Core on RV64

  `prevector<28, unsigned char>` keeps up to 28 bytes in the object itself. This file covers the
  copy constructor for such contents.

  Checked claims:
  * `leads_scriptCopy`: the new object has the same bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open ScriptCopy (Copied)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word} {bytes : List UInt8}

/-- The low half of a small word is the word. -/
private theorem stored_size {n : Nat} (small : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n >>> 0).setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The registers of the byte loop before the byte `i`. -/
private def Looping (r : Nat → Word) (cell : Word) (n i : Nat) (u : Nat → Word) : Prop :=
  u 15 = r 10 + BitVec.ofNat 64 i ∧ u 11 = r 11 + BitVec.ofNat 64 i ∧
    u 13 = r 10 + BitVec.ofNat 64 n ∧ u 2 = r 2 - 80#64 ∧ u 20 = cell ∧
    Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r

set_option maxRecDepth 65536 in
/-- One round of the byte loop. -/
private theorem round {i n : Nat} (code : Linked p CoreBlockRV64.image heap)
    (source : Shown p.readable 1 (r 11 + BitVec.ofNat 64 i, 1))
    (dst : Owned p.readable p.writable 1 (r 10 + BitVec.ofNat 64 i, 1))
    (now : Looping r cell n i u) :
    Leads p lib ⟨coreRV64ScriptCopyBase + 90#64, u, heap⟩ fun t =>
      t.pc = (if r 10 + BitVec.ofNat 64 (i + 1) = r 10 + BitVec.ofNat 64 n then
        coreRV64ScriptCopyBase + 106#64 else coreRV64ScriptCopyBase + 90#64) ∧
      Changes [(r 10 + BitVec.ofNat 64 i, 1)] heap t.mem ∧
      readLE t.mem (r 10 + BitVec.ofNat 64 i) 1 = readLE heap (r 11 + BitVec.ofNat 64 i) 1 ∧
      Looping r cell n (i + 1) t.regs := by
  obtain ⟨u15, u11, u13, u2, u20, kept⟩ := now
  have code' := code .scriptCopy
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rv_run code' 90 106
  rw [step, step]
  refine .done ⟨?_, by dsimp only; region, by dsimp only; rv_fact; exact clip_byte _ _,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_fact,
    by dsimp only; rv_fact, by dsimp only; rv_keeps⟩
  by_cases last : r 10 + BitVec.ofNat 64 n = r 10 + BitVec.ofNat 64 (i + 1)
  · rw [ite_eq_left last.symm, ite_eq_left last.symm]
    rfl
  · rw [ite_eq_right (Ne.symm last), ite_eq_right (Ne.symm last)]
    rfl

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem leave {rs : List (Word × Nat)} {out : (Nat → Word) → Memory → Prop}
    (host : Host p lib cell heap) (code : Linked p CoreBlockRV64.image heap)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 80#64, 80))
    (saved : Copied cell r heap) {i n : Nat} (now : Looping r cell n i u)
    (changes : Changes rs m heap) (done : ∀ q, out q heap) :
    Leads p lib ⟨coreRV64ScriptCopyBase + 106#64, u, heap⟩
      (Returned ⟨coreRV64ScriptCopyBase, r, m⟩ rs out) := by
  obtain ⟨-, -, -, u2, u20, kept⟩ := now
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := host
  have code' := code .scriptCopy
  rv_run code'
  rv_run code'
  rv_return
  exact done _

set_option maxRecDepth 65536 in
/-- The copy constructor of a script with 1 to 28 bytes. -/
theorem leads_scriptCopy (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 80#64, 80))
    (source : Shown p.readable 8 (r 11, 32)) (dst : Owned p.readable p.writable 8 (r 10, 32))
    (one : Apart (r 2 - 80#64, 80) (r 11, 32)) (two : Apart (r 2 - 80#64, 80) (r 10, 32))
    (apart : Apart (r 10, 32) (r 11, 32)) (text : TempScript p H (r 11) bytes (r 11) m)
    (some : 0 < bytes.length) (short : bytes.length ≤ 28) :
    Leads p lib ⟨coreRV64ScriptCopyBase, r, m⟩
      (Returned ⟨coreRV64ScriptCopyBase, r, m⟩ [(r 10, 32), (r 2 - 80#64, 80)]
        fun _ heap => TempScript p H (r 10) bytes (r 10) heap) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, null⟩ := host
  have code' := code .scriptCopy
  have size := text.size
  rw [ite_eq_left short] at size
  have few : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have old : Later p m m := .refl
  rv_run code'
  rw [sext_word (by omega), few]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  rv_run code' 90
  have near : r 11 + BitVec.ofNat 64 bytes.length ≠ r 11 := fun eq => by
    have := ofNat_zero (n := bytes.length) (by omega) (by
      rw [← add_sub_cancel_word (r 11) (BitVec.ofNat 64 bytes.length), eq, BitVec.sub_self])
    omega
  rw [up_down (by omega), BitVec.add_comm _ (r 11), ite_eq_right near, add_sub_cancel_word,
    BitVec.add_comm _ (r 10)]
  refine leads_pause (known := fun fin => Changes [(r 10, 32), (r 2 - 80#64, 80)] m fin ∧
      Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Copied cell r fin ∧
      readLE fin (r 10 + 28#64) 4 = BitVec.ofNat 64 bytes.length)
    ⟨by region, by assumption, by assumption, by constructor <;> rv_fact, by
      rv_fact
      exact stored_size (by omega)⟩ ?_
  rintro fin ⟨changes, host, code, saved, total⟩
  have wrap := dst.write.1
  have out := owned_slice dst (o := 0) (k := bytes.length) (by omega)
  have from_ := shown_slice source (o := 0) (k := bytes.length) (by omega)
  rw [BitVec.add_zero] at out from_
  refine (leads_copyLoop (R := fun i u => Looping r cell bytes.length i u)
    (start := fin) (src := r 11) (d := r 10) (data := bytes)
    (head := coreRV64ScriptCopyBase + 90#64) (done := coreRV64ScriptCopyBase + 106#64) some
    (fun i u heap lt same from_ out now => round (code.frozen same) from_ out now) from_
    (text.same.copied (changes_copy changes ?_)) ?_ out ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩).bind ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨apart.mono_right (.head (by omega)), one.mono_right (.head (by omega))⟩
  · exact (apart.mono (.head (by omega))).mono_right (.head (by omega))
  · have := wrap
    dsimp only at this
    omega
  case refine_9 => rv_keeps
  iterate 5 rv_fact
  rintro ⟨pc, w, fin'⟩ ⟨at_, stores, spelled, now⟩
  dsimp only at at_ stores spelled now
  subst at_
  have still := changes_frozen (p := p) stores (by simpa using out.write)
  have old : Later p fin fin' := still
  have saved' : Copied cell r fin' := by
    obtain ⟨s1, s8, s9, s18, s19, s20, s21, sg⟩ := saved
    have near : Apart (r 10, bytes.length) (r 2 - 80#64, 80) :=
      two.symm.mono (.head (by omega))
    constructor <;> rv_fact
  have total' : readLE fin' (r 10 + 28#64) 4 = BitVec.ofNat 64 bytes.length := by
    rw [← total]
    have apart' := (slice_apart (a := r 10) (o := 0) (k := bytes.length) (q := 28) (j := 4)
      (by omega) (by omega)).symm
    rw [BitVec.add_zero] at apart'
    exact read_copied (changes_copy stores (by simpa using apart'))
  have whole : Changes [(r 10, 32), (r 2 - 80#64, 80)] fin fin' :=
    changes_parts stores (by simpa using .inl (.head (by omega)))
  refine leave (host.frozen still) (code.frozen still) link stack saved' now
    (changes.trans whole) fun q => ⟨?_, .inl ⟨short, rfl⟩, ?_, spelled⟩
  · rw [ite_eq_left short]
    exact total'
  · have := wrap
    dsimp only at this
    omega

end BtcLean.Impl.ISA.RV64.Chain
