import BtcLean.Impl.ISA.ControlFields
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.TreePathCommit
import BtcLean.Impl.ISA.SliceAt

/-!
  # The parsed control block in the frame of verifyWitnessProgram on RV64

  The copied structure of 56 bytes is an argument of the commitment check. Its
  two slices point into the control block, which is an item of the witness.

  Checked claims:
  * For a control block of `n` nodes the structure holds the internal key, the
    parity, the leaf version and the nodes.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn BlockRegs)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (InVerify)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot (argument_part)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp g pc x c : Word} {depth cost n e : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l k : Fields} {r : Nat → Word}
  {control : List UInt8}

private theorem word_nat {k : Nat} (small : k < 2 ^ 64) : (word k).toNat = k :=
  Nat.mod_eq_of_lt small

private theorem low_byte {m : Memory} {a v : Word} (h : readLE m a 1 = v) :
    v.truncate 8 = m a := by
  rw [← h]
  simp [readLE]

/-- The structure is the argument of the commitment check. -/
theorem parsedFields (h : InVerify p H sp g depth I start first pc l cost s)
    (sub : ∀ q ∈ parts r x k, q ∈ l) (deep : e ≤ depth)
    (item : SliceAt (fun x => p.readable x ∧ I x) start c control)
    (size : control.length = 33 + 32 * n) (limit : (readLE start (c + 16) 8).toNat < 2 ^ 63)
    (regs : BlockRegs (readLE start c 8) (readLE start (c + 16) 8)
      (readLE start (readLE start c 8) 1) (control.length - 33) r) :
    ControlFields p H ⟨sp, e, 64⟩ s.mem (sp + word 248) ((control.drop 1).take 32)
      (control.drop 33) (control.headD 0 &&& 1 == 1) (control.headD 0 &&& 0xfe) := by
  obtain ⟨r10, r11, r12, r13, r14, r15, r16, r17⟩ := regs
  have frame := h.locals.frame
  have know (o w : Nat) (v : Word) (mem : (o, w, v) ∈ parts r x k) :
      readLE s.mem (sp + word o) w = v := h.locals.holds _ (sub _ mem)
  have shift (a b : Nat) : sp + word a + word b = sp + word (a + b) := by
    rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add]
  obtain ⟨-, room, span, bytes⟩ := item
  have wrap := span.1
  generalize readLE start c 8 = ptr at *
  generalize readLE start (c + 16) 8 = cap at *
  have w0 := know 248 8 (r 10) (by simp)
  have w8 := know 256 8 (r 11) (by simp)
  have w16 := know 264 8 (r 12) (by simp)
  have w32 := know 280 8 (r 15) (by simp)
  have w40 := know 288 8 (r 16) (by simp)
  have w48 := know 296 8 (r 17) (by simp)
  have copy := (know 272 8 x (by simp)).trans (know 328 8 x (by simp)).symm
  have b0 := know 328 1 (r 13 &&& 0xff) (by simp)
  have b1 := know 329 1 (r 14 &&& 0xff) (by simp)
  have head : (control.headD 0).toBitVec = start ptr := by
    have part := congrArg (·[0]?) bytes
    have pos : 0 < control.length := by omega
    simp only [ShaReply.argument, List.getElem?_ofFn, word_nat (k := control.length) (by omega),
      pos, dite_true, List.getElem?_eq_getElem pos, Option.some.injEq] at part
    change UInt8.ofBitVec (start (ptr + 0#64)) = _ at part
    rw [BitVec.add_zero] at part
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem pos,
      Option.getD_some, ← part]
  have first_ : readLE start ptr 1 = (start ptr).zeroExtend 64 := by simp [readLE]
  have key : SliceArg p H ⟨sp, e, 64⟩ s.mem (ptr + word 1) 32 (cap + -1)
      ((control.drop 1).take 32) := by
    have long : ((control.drop 1).take 32).length = 32 := by
      rw [List.length_take, List.length_drop]
      omega
    refine ⟨by rw [long]; rfl, ?_, ?_, ?_⟩
    · rw [long, BitVec.toNat_add]
      have one : (-1 : Word).toNat = 2 ^ 64 - 1 := by decide
      omega
    · rw [long]
      have part := span.field 1 32 (by omega)
      exact (Source.input frame (part.mono fun _ h => h.1) (part.mono fun _ h => h.2)).enter frame
        deep (show 64 ≤ 424 by decide)
    · have part := span.field 1 32 (by omega)
      exact (frame.argument (len := 32) (part.mono fun _ h => h.2)).trans
        (argument_part (l := 32) (by omega) (by omega) bytes)
  have proof : SliceArg p H ⟨sp, e, 64⟩ s.mem (r 15) (word (control.length - 33)) (cap + -33)
      (control.drop 33) := by
    have room' : (cap + -33).toNat = cap.toNat - 33 := by
      rw [BitVec.toNat_add]
      have all : (-33 : Word).toNat = 2 ^ 64 - 33 := by decide
      omega
    refine ⟨by rw [List.length_drop], by rw [List.length_drop, room']; omega, ?_, ?_⟩
    all_goals rw [r15]
    all_goals by_cases full : cap = 33
    · rw [ite_eq_left full]
      have none_ : (control.drop 33).length = 0 := by
        rw [List.length_drop]
        have : cap.toNat = 33 := by rw [full]; rfl
        omega
      rw [none_]
      have part := span.field 0 0 (by omega)
      exact (Source.input frame (part.mono fun _ h => h.1) (part.mono fun _ h => h.2)).enter frame
        deep (show 64 ≤ 424 by decide)
    · rw [ite_eq_right full, List.length_drop]
      have part := span.field 33 (control.length - 33) (by omega)
      exact (Source.input frame (part.mono fun _ h => h.1) (part.mono fun _ h => h.2)).enter frame
        deep (show 64 ≤ 424 by decide)
    · have none_ : control.length - 33 = 0 := by
        have : cap.toNat = 33 := by rw [full]; rfl
        omega
      rw [none_, List.drop_eq_nil_of_le (by omega)]
      rfl
    · rw [ite_eq_right full]
      have part := span.field 33 (control.length - 33) (by omega)
      refine (frame.argument (len := word (control.length - 33)) (by
        rw [word_nat (by omega)]
        exact part.mono fun _ h => h.2)).trans ((argument_part (k := 33)
          (l := control.length - 33) (size := control.length) (by omega) (by omega) bytes).trans
            (List.take_of_length_le (by rw [List.length_drop])))
  refine {
    source := .slot frame deep (by decide) (show 248 + 56 ≤ 424 by decide)
    line := ?_
    key := ?_
    some := ?_
    parity := ?_
    leaf := ?_
    proof := ?_ }
  · have := frame.aligned
    dsimp only at this
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [shift, shift, w0, w8, w16, r10, r11, r12]
    exact key
  · rw [w0, r10]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add] at this
    change (ptr.toNat + 1) % 2 ^ 64 = 0 at this
    omega
  · have byte := (readLE_byte s.mem (sp + word 272) (i := 0) (w := 8) (by decide)
      (by decide)).symm.trans ((congrArg (fun w : Word => (w >>> (8 * 0)).truncate 8) copy).trans
        (readLE_byte s.mem (sp + word 328) (by decide) (by decide)))
    rw [shift, shift] at byte
    rw [shift, byte, ← low_byte b0, r13, first_, ← head]
    generalize control.headD 0 = b
    bv_decide
  · have byte := (readLE_byte s.mem (sp + word 272) (i := 1) (w := 8) (by decide)
      (by decide)).symm.trans ((congrArg (fun w : Word => (w >>> (8 * 1)).truncate 8) copy).trans
        (readLE_byte s.mem (sp + word 328) (by decide) (by decide)))
    rw [shift, shift] at byte
    rw [shift, byte, ← low_byte b1, r14, first_, ← head]
    generalize control.headD 0 = b
    bv_decide
  · rw [shift, shift, shift, w32, w40, w48, r16, r17]
    exact proof

end BtcLean.Impl.ISA.RV64.WitnessTree
