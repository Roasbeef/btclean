import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.TempScript
import BtcLean.Impl.ISA.X86.Chain.CopyLoop
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The copy of a short script in Core on x86-64

  `prevector<28, unsigned char>` keeps up to 28 bytes in the object itself. This file covers the
  copy constructor for such contents.

  Checked claims:
  * `leads_scriptCopy`: the new object has the same bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Later TempScript add_sub_cancel_word changes_copy changes_frozen
  changes_parts ofNat_zero owned_slice shown_slice slice_apart)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {bytes : List UInt8}

/-- The registers and the memory after the prologue. -/
private structure Frame (p : Permissions) (fs : Word) (n : Nat) (r : Nat → Word) (m heap : Memory) :
    Prop where
  code : Linked p CoreBlockAMD64.image heap
  size : readLE heap (r 7 + 28#64) 4 = BitVec.ofNat 64 n
  s13 : readLE heap (r 4 - 8#64) 8 = r 13
  s12 : readLE heap (r 4 - 16#64) 8 = r 12
  s5 : readLE heap (r 4 - 24#64) 8 = r 5
  s3 : readLE heap (r 4 - 32#64) 8 = r 3
  sg : readLE heap (r 4 - 48#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 7, 32), (r 4 - 56#64, 56)] m heap

/-- The registers of the loop before the byte `i`. -/
private def Looping (r : Nat → Word) (n i : Nat) (u : Nat → Word) : Prop :=
  u 0 = r 7 ∧ u 2 = .ofNat 64 i ∧ u 6 = r 6 ∧ u 7 = .ofNat 64 n ∧ u 4 = r 4 - 56#64 ∧
    Keeps [14, 15, 48] u r

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
private theorem round {n i : Nat} (lt : i < n) (small : n < 2 ^ 64)
    (code : Linked p CoreBlockAMD64.image heap)
    (source : Shown (reads p) 1 (r 6 + BitVec.ofNat 64 i, 1))
    (dst : Owned (reads p) (writes p) 1 (r 7 + BitVec.ofNat 64 i, 1))
    (now : Looping r n i u) :
    Leads p lib ⟨coreAMD64ScriptCopyBase + 88#64, u, g, heap, fs⟩ fun t =>
      t.pc = (if i + 1 = n then coreAMD64ScriptCopyBase + 104#64
        else coreAMD64ScriptCopyBase + 88#64) ∧ t.fsBase = fs ∧
      Changes [(r 7 + BitVec.ofNat 64 i, 1)] heap t.mem ∧
      readLE t.mem (r 7 + BitVec.ofNat 64 i) 1 = readLE heap (r 6 + BitVec.ofNat 64 i) 1 ∧
      Looping r n (i + 1) t.regs := by
  obtain ⟨u0, u2, u6, u7, u4, kept⟩ := now
  have code' := code .scriptCopy
  x_run code' 88 104
  have step : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add ..).symm
  rw [step]
  refine .done ⟨?_, rfl, by dsimp only; region, by dsimp only; x_fact; exact clip_byte _ _,
    by dsimp only; x_fact, by dsimp only; x_fact, by dsimp only; x_fact, by dsimp only; x_fact,
    by dsimp only; x_fact, by dsimp only; x_keeps⟩
  by_cases last : i + 1 = n
  · rw [ite_eq_left last, ite_eq_left (by rw [last])]
    rfl
  · rw [ite_eq_right last, ite_eq_right fun same =>
      last ((ofNat_same (by omega) small).mp same)]
    rfl

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem leave {out : (Nat → Word) → Memory → Prop} {n i : Nat} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 56#64, 56)) (top : Shown (reads p) 8 (r 4, 8))
    (dst : Owned (reads p) (writes p) 8 (r 7, 32)) (two : Apart (r 4 - 56#64, 64) (r 7, 32))
    (now : Looping r n i u) (frame : Frame p fs n r m heap) (done : ∀ q, out q heap) :
    Leads p lib ⟨coreAMD64ScriptCopyBase + 104#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64ScriptCopyBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 56#64, 56)]
        out) := by
  obtain ⟨-, -, -, -, u4, kept⟩ := now
  obtain ⟨code, size, s13, s12, s5, s3, sg, changes⟩ := frame
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .scriptCopy
  x_run code'
  x_run code'
  x_return
  exact done _

set_option maxRecDepth 65536 in
/-- The copy constructor of a script with 1 to 28 bytes. -/
theorem leads_scriptCopy (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 56#64, 56)) (top : Shown (reads p) 8 (r 4, 8))
    (source : Shown (reads p) 8 (r 6, 32)) (dst : Owned (reads p) (writes p) 8 (r 7, 32))
    (one : Apart (r 4 - 56#64, 64) (r 6, 32)) (two : Apart (r 4 - 56#64, 64) (r 7, 32))
    (apart : Apart (r 7, 32) (r 6, 32)) (text : TempScript (user p) H (r 6) bytes (r 6) m)
    (some : 0 < bytes.length) (short : bytes.length ≤ 28) :
    Leads p lib ⟨coreAMD64ScriptCopyBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64ScriptCopyBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 56#64, 56)]
        fun _ heap => TempScript (user p) H (r 7) bytes (r 7) heap) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .scriptCopy
  have size := text.size
  rw [ite_eq_left short] at size
  have few : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  x_run code'
  rw [narrow_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  x_run code'
  have near : r 6 + BitVec.ofNat 64 bytes.length ≠ r 6 := fun eq => by
    have := ofNat_zero (n := bytes.length) (by omega) (by
      rw [← add_sub_cancel_word (r 6) (BitVec.ofNat 64 bytes.length), eq, BitVec.sub_self])
    omega
  have total : ((BitVec.ofNat 32 bytes.length).setWidth 64 : Word) = .ofNat 64 bytes.length :=
    wide_small (by omega)
  rw [ite_eq_right (by rwa [total])]
  x_run code' 88
  simp only [total, add_sub_cancel_word] at code ⊢
  refine leads_pause (known := fun fin => Frame p fs bytes.length r m fin)
    ⟨by assumption, by
      x_fact
      rw [BitVec.ushiftRight_zero, narrow_ofNat, total], by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact, by region⟩ ?_
  rintro fin frame
  have wrap := dst.write.1
  have out := owned_slice dst (o := 0) (k := bytes.length) (by omega)
  have from_ := shown_slice source (o := 0) (k := bytes.length) (by omega)
  rw [BitVec.add_zero] at out from_
  have gap : Apart (r 7, bytes.length) (r 6, bytes.length) :=
    (apart.mono (.head (by omega))).mono_right (.head (by omega))
  refine from_there (leads_byteLoop (R := fun i u => Looping r bytes.length i u) (start := fin)
    (src := r 6) (d := r 7) (data := bytes) (head := coreAMD64ScriptCopyBase + 88#64)
    (done := coreAMD64ScriptCopyBase + 104#64) some
    (fun i u g heap lt same from_ out now => round lt (by omega) (frame.code.frozen same) from_ out
      now) from_ (text.same.copied (changes_copy frame.changes ?_)) gap out ?_
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) fun w g last ⟨stores, spelled, now⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨apart.mono_right (.head (by omega)),
      (one.mono (by region)).mono_right (.head (by omega))⟩
  · dsimp only at wrap
    omega
  case refine_8 => x_keeps
  iterate 5 x_fact
  have still := changes_frozen (p := user p) stores (by simpa using out.write)
  have old : Later (user p) fin last := still
  obtain ⟨code, size, s13, s12, s5, s3, sg, changes⟩ := frame
  have near : Apart (r 4 - 56#64, 56) (r 7, bytes.length) :=
    (two.mono (.head (by decide))).mono_right (.head (by omega))
  have size' : readLE last (r 7 + 28#64) 4 = BitVec.ofNat 64 bytes.length := by
    have apart := slice_apart (a := r 7) (o := 0) (k := bytes.length) (q := 28) (j := 4)
      (by omega) (by omega)
    rw [BitVec.add_zero] at apart
    exact (read_copied (changes_copy stores (by simpa using apart.symm))).trans size
  have whole : Changes [(r 7, 32), (r 4 - 56#64, 56)] fin last :=
    changes_parts stores (by simpa using .inl (.head (by omega)))
  refine leave (n := bytes.length) host link df stack top dst two now ⟨code.frozen still, size',
    ?_, ?_, ?_, ?_, ?_, changes.trans whole⟩ fun q => ⟨?_, .inl ⟨short, rfl⟩, ?_, spelled⟩
  iterate 5 x_fact
  · rw [ite_eq_left short]
    exact size'
  · dsimp only at wrap
    omega

end BtcLean.Impl.ISA.X86.Chain
