import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.TaprootTools
import BtcLean.Impl.ISA.RV64.TaprootReady
import BtcLean.Impl.ISA.TaprootModes

/-!
  # The error returns of the btcd BIP341 signature hash on RV64

  BIP341 leaves two cases without a message: a hash type that it does not
  define, and SINGLE without an output at the index of the signed input. The
  function returns a nil slice and a static error for both.

  Checked claims:
  * The hash type test rejects every byte that BIP341 does not define.
  * Both returns restore the stack pointer and pass an error that is not nil.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot (isValidHashType)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {v : Args} {kind : UInt8} {l : Fields}

/-- The hash type of the call is a byte that BIP341 does not define. -/
theorem reject (h : Ready p H sp g depth I start start (here + 142) l cost s)
    (code : Linked p I start (here, btcdRV64TaprootSignatureHash)) (type : (208, 4, typeWord v) ∈ l)
    (byte : typeWord v = kind.toBitVec.zeroExtend 64) (bad : isValidHashType kind = false) :
    CheckedArrives p s fun u => Ready p H sp g depth I start start (here + 1224) l cost u := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have cell : readLE s.mem (sp + 208) 4 = typeWord v := h.know (208, 4, _) type
  have high := odd_type kind bad
  rw [← byte] at high
  rv_window text ex
  simp only [h.stack, cell]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_right fun yes => high.1 (of_decide_eq_true yes)]
  rv_window text ex
  rw [ite_eq_left (decide_eq_true high.2)]
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl⟩

/-- Both error returns pass a static error. -/
theorem fail {a b : Word} {code : Array (BitVec 8)}
    (h : Ready p H sp g depth I start start a l cost s)
    (at_ : a = here + 1224 ∧ b = btcdRV64ErrSighashTypeBase ∧ code = btcdRV64ErrSighashType ∨
      a = here + 1074 ∧ b = btcdRV64ErrSighashSingleBase ∧ code = btcdRV64ErrSighashSingle)
    (text : Linked p I start (here, btcdRV64TaprootSignatureHash))
    (words : Constant p I start (b, code)) (saved : (0, 8, link) ∈ l)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u =>
      u.pc = link ∧ u.regs 2 = sp + 192 ∧ u.regs 27 = g ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
        u.regs 12 = 0 ∧ u.regs 13 ≠ 0 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have ex := text.1
  have text := text.now h.locals.frame
  dsimp only at text ex
  have back : readLE s.mem sp 8 = link := by
    simpa [word] using h.know (0, 8, _) saved
  have base : DataAccess p.readable sp 8 := by
    simpa [word] using h.get (q := word 0) (k := 8) (by decide)
  have loaded := words.now h.locals.frame
  have all : Span (fun x => p.readable x ∧ I x) b code.size :=
    ⟨words.1.1, fun j lt => ⟨words.1.2 j lt, words.2.1.2 j lt⟩⟩
  rcases at_ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have w0 : readLE s.mem (btcdRV64ErrSighashTypeBase + word 0) 8 = 0x5e74a8 :=
      (Text.readText (by decide) loaded 0 8 (by decide)).trans (by decide +kernel)
    have a0 := field all (by decide) 0 8 (by decide) (.inr rfl) rfl
    have a8 := field all (by decide) 8 8 (by decide) (.inr rfl) rfl
    rv_window text ex
    simp only [h.stack, back]
    rw [show here + (7967944#64 + -1864) = btcdRV64ErrSighashTypeBase + word 0 by decide,
      show here + (7967952#64 + -1864) = btcdRV64ErrSighashTypeBase + word 8 by decide, w0]
    exact ⟨a0.1, a8.1, base, even, trivial, h.thread, trivial, trivial, trivial, by decide, trivial⟩
  have w0 : readLE s.mem (btcdRV64ErrSighashSingleBase + word 0) 8 = 0x5e74a8 :=
    (Text.readText (by decide) loaded 0 8 (by decide)).trans (by decide +kernel)
  have a0 := field all (by decide) 0 8 (by decide) (.inr rfl) rfl
  have a8 := field all (by decide) 8 8 (by decide) (.inr rfl) rfl
  rv_window text ex
  simp only [h.stack, back]
  rw [show here + (7967794#64 + -1698) = btcdRV64ErrSighashSingleBase + word 0 by decide,
    show here + (7967802#64 + -1698) = btcdRV64ErrSighashSingleBase + word 8 by decide, w0]
  exact ⟨a0.1, a8.1, base, even, trivial, h.thread, trivial, trivial, trivial, by decide, trivial⟩

end BtcLean.Impl.ISA.RV64.Taproot
