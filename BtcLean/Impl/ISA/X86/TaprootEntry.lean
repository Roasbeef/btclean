import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.TaprootReady

/-!
  # The entry of the btcd BIP341 signature hash on x86-64

  The function opens a frame of 184 bytes, saves its arguments and allocates
  the options object. The caller passes its options on the stack.

  Checked claims:
  * Every stack that has room for the function passes its stack check.
  * The function continues with a zero options object.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The registers of the call. -/
structure Passes (v : Args) (r : Nat → Word) : Prop where
  /-- The cached hashes. -/
  hashes : r 0 = v.hashes
  /-- The hash type. -/
  type : (r 3).truncate 32 = v.hashType.toBitVec
  /-- The transaction. -/
  tx : r 1 = v.tx
  /-- The index. -/
  index : r 7 = v.index
  /-- The table of spent outputs. -/
  prevs : r 6 = v.prevs
  /-- Its length. -/
  count : r 8 = v.count

/-- The words above the stack pointer of the caller. The options are `n`
pointers at `list`. -/
abbrev onStack (link list n : Word) : Fields := [(0, 8, link), (8, 8, list), (16, 8, n)]

/-- The words that the function saves before it allocates. -/
abbrev entered (link : Word) (v : Args) (list n : Word) : Fields :=
  [(248, 8, v.prevs), (256, 8, v.count), (240, 8, v.index), (232, 8, v.tx),
    (224, 4, typeWord v), (216, 8, v.hashes), (184, 8, link), (192, 8, list), (200, 8, n)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link list n : Word}
  {D depth e : Nat} {I : Word → Prop} {start : Memory} {s : State} {post : State → Prop}
  {v : Args}

/-- The prologue saves the arguments and asks for the options object. -/
theorem enter (user : Canonical p) (code : Linked p I start (here, btcdAMD64TaprootSignatureHash))
    (h : GoLocals writerAssert p H ⟨S, D, 88⟩ g I start start [(32, 56)] (onStack link list n) 0
      s.mem)
    (deep : 192 ≤ D) (run : Runs here S g s) (args : Passes v s.regs) :
    CheckedArrives p s fun u =>
      Ready p H (S - word 184) g (D - 184) I start start
        (Calls btcdAMD64NewObjectBase (here + 86) (S - word 184) g) (entered link v list n) 0 u ∧
        u.regs 0 = GoType.options.base := by
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound
  have low : (S - word 56).toNat = S.toNat - 56 := StackArea.below_nat (by omega)
  have seat : GoLocals writerAssert p H ⟨S - word 184, D - 184, 272⟩ g I start start area
      [(184, 8, link), (192, 8, list), (200, 8, n)] 0 s.mem := h.deeper (k := 184)
        (by change 184 ≤ D; omega) rfl
  have eight (off : Nat) (w : Word) (q : Memory) :
      readLE (storeLE 8 q (S - word 184 + word off) w) (S - word 184 + word off) 8 = w :=
    Scan.read_eight _ _ _
  have down : S + -56 = S - word 56 := (BitVec.sub_eq_add_neg _ _).symm
  have bp : S - 8 = S - word 184 + word 176 := by simp only [word]; bv_decide
  have at_ : S - word 184 + word 176 - 176 = S - word 184 := by simp only [word]; bv_decide
  x86_block text
  simp only [zeroAdd, run.stack, run.thread, down]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [low]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user seat code 176 8 (of_decide_eq_true rfl) (by decide) (eight _ _)
    fun q0 seat text => ?_
  have seat := seat.forget (l' := [(184, 8, link), (192, 8, list), (200, 8, n)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, at_, args.hashes]
  refine put user seat code 216 8 (of_decide_eq_true rfl) (by decide) (eight _ _)
    fun q1 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put (x := typeWord v) user seat code 224 4 (of_decide_eq_true rfl) (by decide)
    (fun q => (RV64.slot_four _ _ _).trans ?_) fun q2 seat text => ?_
  · rw [typeWord, ← args.type]
    bv_decide
  x86_block text
  simp only [zeroAdd, args.tx]
  refine put user seat code 232 8 (of_decide_eq_true rfl) (by decide) (eight _ _)
    fun q3 seat text => ?_
  x86_block text
  simp only [zeroAdd, args.index]
  refine put user seat code 240 8 (of_decide_eq_true rfl) (by decide) (eight _ _)
    fun q4 seat text => ?_
  x86_block text
  simp only [zeroAdd, args.count]
  refine put user seat code 256 8 (of_decide_eq_true rfl) (by decide) (eight _ _)
    fun q5 seat text => ?_
  x86_block text
  simp only [zeroAdd, args.prevs]
  refine put user seat code 248 8 (of_decide_eq_true rfl) (by decide) (eight _ _)
    fun q6 seat text => ?_
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    ⟨.of (m := q6) ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩ (by decide), by exact seat.called (by omega)⟩,
    by change here + _ = _; decide⟩

end BtcLean.Impl.ISA.X86.Taproot
