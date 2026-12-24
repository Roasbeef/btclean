import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.RV64.TaprootChoice
import BtcLean.Impl.ISA.RV64.TaprootReady

/-!
  # The entry of the btcd BIP341 signature hash on RV64

  The function opens a frame of 192 bytes, saves its arguments and allocates
  the options object.

  Checked claims:
  * Every stack that has room for the function passes its stack check.
  * The function continues with a zero options object.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The registers of the call. The options of the caller are `n` pointers at
`list`. -/
structure Passes (v : Args) (list n : Word) (r : Nat → Word) : Prop where
  /-- The cached hashes. -/
  hashes : r 10 = v.hashes
  /-- The hash type. -/
  type : (r 11).truncate 32 = v.hashType.toBitVec
  /-- The transaction. -/
  tx : r 12 = v.tx
  /-- The index. -/
  index : r 13 = v.index
  /-- The table of spent outputs. -/
  prevs : r 14 = v.prevs
  /-- Its length. -/
  count : r 15 = v.count
  /-- The options. -/
  list : r 17 = list
  /-- Their number. -/
  size : r 8 = n

/-- The words that the function saves before it allocates. -/
abbrev entered (link : Word) (v : Args) (list n : Word) : Fields :=
  [(232, 8, v.prevs), (240, 8, v.count), (256, 8, list), (264, 8, n), (224, 8, v.index),
    (216, 8, v.tx), (208, 4, typeWord v), (200, 8, v.hashes), (0, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link list n : Word}
  {D depth e : Nat} {I : Word → Prop} {start : Memory} {s : State} {post : State → Prop}
  {v : Args}

/-- The function stores a word at the base of its frame. -/
private theorem putBase {pc w : Word} {r : Nat → Word} {l : Fields} {m : Memory}
    (h : GoLocals writerAssert p H ⟨sp, depth, 280⟩ g I start start area l 0 m)
    (code : Linked p I start (here, btcdRV64TaprootSignatureHash)) (avoid : Avoid l [(0, 8)] 280)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, 280⟩ g I start start area
      ((0, 8, w) :: l) 0 q → Text.Mapped here btcdRV64TaprootSignatureHash q →
      CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable sp 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m sp w⟩ post := by
  have done := put (w := w) h code 0 8 avoid (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) run
  rwa [show sp + word 0 = sp from BitVec.add_zero _] at done

/-- The prologue saves the arguments and asks for the options object. -/
theorem enter (code : Linked p I start (here, btcdRV64TaprootSignatureHash))
    (h : GoLocals writerAssert p H ⟨S, D, 88⟩ g I start start [(8, 80)] [] 0 s.mem)
    (deep : 192 ≤ D) (pc : s.pc = here) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (args : Passes v list n s.regs) :
    CheckedArrives p s fun u =>
      Ready p H (S - word 192) g (D - 192) I start start btcdRV64NewObjectTrampolineBase
        (entered link v list n) 0 u ∧ u.regs 1 = here + 100 ∧ u.regs 10 = GoType.options.base := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound
  have below : (S + -64).toNat = S.toNat - 64 := by
    rw [show S + -64 = S - word 64 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  have seat : GoLocals writerAssert p H ⟨S - word 192, D - 192, 280⟩ g I start start area [] 0
      s.mem := h.deeper (k := 192) deep rfl
  have base : S + -192 = S - word 192 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, ret, base]
  refine putBase seat code (of_decide_eq_true rfl) fun q0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine putBase (seat.forget fun _ => .tail _) code (of_decide_eq_true rfl) fun q1 seat text => ?_
  rv_window text ex
  simp only [args.hashes]
  refine put seat code 200 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q2 seat text => ?_
  rv_window text ex
  refine put (x := typeWord v) seat code 208 4 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (slot_four _ _ _).trans ?_) fun q3 seat text => ?_
  · rw [typeWord, ← args.type]
    bv_decide
  rv_window text ex
  simp only [args.tx]
  refine put seat code 216 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q4 seat text => ?_
  rv_window text ex
  simp only [args.index]
  refine put seat code 224 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q5 seat text => ?_
  rv_window text ex
  simp only [args.size]
  refine put seat code 264 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q6 seat text => ?_
  rv_window text ex
  simp only [args.list]
  refine put seat code 256 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q7 seat text => ?_
  rv_window text ex
  simp only [args.count]
  refine put seat code 240 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q8 seat text => ?_
  rv_window text ex
  simp only [args.prevs]
  refine put seat code 232 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q9 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Taproot
