import BtcLean.Impl.ISA.X86.TaprootReady
import BtcLean.Impl.ISA.TaprootModes

/-!
  # The error returns of the btcd BIP341 signature hash on x86-64

  BIP341 leaves two cases without a message: a hash type that it does not
  define, and SINGLE without an output at the index of the signed input. The
  function returns a nil slice and a static error for both.

  Checked claims:
  * The hash type test rejects every byte that BIP341 does not define.
  * Both returns restore the stack pointer and pass an error that is not nil.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot (isValidHashType)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {v : Args} {kind : UInt8} {l : Fields}

private theorem three : BitVec.zeroExtend 64 (BitVec.truncate 32 (3 : Word)) = 3 := by decide

private theorem two : BitVec.zeroExtend 64 (BitVec.truncate 32 (2 : Word)) = 2 := by decide

private theorem shifts (x : Word) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x))) =
      x <<< 32 >>> 32 := by bv_decide

/-- The flags of an unsigned comparison that is not above. -/
private theorem notAbove {x y : Word} :
    (decide (x.toNat < y.toNat) || x == y) = true ↔ x.toNat ≤ y.toNat := by
  rw [Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq, ← BitVec.toNat_inj]
  omega

/-- The hash type of the call is a byte that BIP341 does not define. -/
theorem reject (user : Canonical p)
    (h : Ready p H sp g depth I start start (Runs (here + 143) sp g) l cost s)
    (code : Linked p I start (here, btcdAMD64TaprootSignatureHash))
      (type : (224, 4, typeWord v) ∈ l)
    (byte : typeWord v = kind.toBitVec.zeroExtend 64) (bad : isValidHashType kind = false) :
    CheckedArrives p s fun u =>
      Ready p H sp g depth I start start (Runs (here + 1713) sp g) l cost u := by
  refine from_pc h.run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have run := h.run
  dsimp only at text ex
  have cell : readLE s.mem (sp + 224) 4 = typeWord v := h.know (224, 4, _) type
  have high := odd_type kind bad
  rw [← byte] at high
  x86_block text
  simp only [zeroAdd, run.stack, cell, clean, three]
  refine ⟨h.get user (by decide), ?_⟩
  rw [ite_eq_right fun yes => high.1 (notAbove.mp yes)]
  x86_block text
  simp only [zeroAdd, shifts, two]
  rw [ite_eq_left (by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, notAbove]
    exact Nat.not_le.mpr high.2)]
  exact ⟨by dsimp only; decide, _, .refl, h.goto (run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl⟩

/-- Both error returns pass a static error. -/
theorem fail {a b : Word} {code : Array (BitVec 8)} (user : Canonical p)
    (h : Ready p H sp g depth I start start (Runs a sp g) l cost s)
    (at_ : a = here + 1713 ∧ b = btcdAMD64ErrSighashTypeBase ∧ code = btcdAMD64ErrSighashType ∨
      a = here + 1543 ∧ b = btcdAMD64ErrSighashSingleBase ∧ code = btcdAMD64ErrSighashSingle)
    (text : Linked p I start (here, btcdAMD64TaprootSignatureHash))
    (words : Constant p I start (b, code)) (saved : (184, 8, link) ∈ l)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u =>
      Runs link (sp + 192) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧ u.regs 1 = 0 ∧ u.regs 7 ≠ 0 ∧
        u.mem = s.mem := by
  refine from_pc h.run.pc ?_
  have ex := text.1
  have text := text.now h.locals.frame
  have run := h.run
  dsimp only at text ex
  have back : readLE s.mem (sp + 184) 8 = link := h.know (184, 8, _) saved
  have loaded := words.now h.locals.frame
  rcases at_ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have w0 : readLE s.mem btcdAMD64ErrSighashTypeBase 8 = 0xafc4a0 := by
      simpa using (BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) loaded 0 8 (by decide)).trans
        (by decide +kernel)
    x86_block text
    simp only [run.stack]
    rw [show here + (1713#64 + (7#64 + 8384344)) = btcdAMD64ErrSighashTypeBase by decide,
      show here + (1713#64 + (7#64 + (7#64 + 8384345))) = btcdAMD64ErrSighashTypeBase + 8 by
        decide, w0]
    exact ⟨user.read (by simpa using words.1.field 0 8 (by decide)),
      user.read (words.1.field 8 8 (by decide)), h.get user (q := 176) (by decide),
      h.get user (q := 184) (by decide), by erw [back]; exact canonical,
      ⟨back, rfl, run.thread, run.low, run.high⟩, by decide⟩
  have w0 : readLE s.mem btcdAMD64ErrSighashSingleBase 8 = 0xafc4a0 := by
    simpa using (BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) loaded 0 8 (by decide)).trans
      (by decide +kernel)
  x86_block text
  simp only [run.stack]
  rw [show here + (1543#64 + (7#64 + 8384530)) = btcdAMD64ErrSighashSingleBase by decide,
    show here + (1543#64 + (7#64 + (7#64 + 8384531))) = btcdAMD64ErrSighashSingleBase + 8 by
      decide, w0]
  exact ⟨user.read (by simpa using words.1.field 0 8 (by decide)),
    user.read (words.1.field 8 8 (by decide)), h.get user (q := 176) (by decide),
    h.get user (q := 184) (by decide), by erw [back]; exact canonical,
    ⟨back, rfl, run.thread, run.low, run.high⟩, by decide⟩

end BtcLean.Impl.ISA.X86.Taproot
