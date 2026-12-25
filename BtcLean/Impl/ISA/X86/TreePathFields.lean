import BtcLean.Impl.ISA.ControlFields
import BtcLean.Impl.ISA.ControlParts
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.TreePathCommit

/-!
  # The parsed control block in the frame of verifyWitnessProgram on x86-64

  The copied structure of 56 bytes is an argument of the commitment check. Its
  two slices point into the control block, which is an item of the witness.

  Checked claims:
  * For a control block of `n` nodes the structure holds the internal key, the
    parity, the leaf version and the nodes.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (BlockRegs ReadyIn)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (InVerify)

variable {p : Permissions} {H : GoHeap} {sp g x c : Word} {depth cost n e : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l k : Fields} {r : Nat → Word}
  {control : List UInt8} {d : State → Prop}

private theorem low_byte {m : Memory} {a v : Word} (h : readLE m a 1 = v) :
    v.truncate 8 = m a := by
  rw [← h]
  simp [readLE]

/-- The structure is the argument of the commitment check. -/
theorem parsedFields (h : InVerify p H sp g depth I start first d l cost s)
    (sub : ∀ q ∈ parts r x k, q ∈ l) (deep : e ≤ depth)
    (item : SliceAt (fun x => p.readable x ∧ I x) start c control)
    (size : control.length = 33 + 32 * n) (limit : (readLE start (c + 16) 8).toNat < 2 ^ 63)
    (regs : BlockRegs (readLE start c 8) (readLE start (c + 16) 8)
      (readLE start (readLE start c 8) 1) (control.length - 33) r) :
    ControlFields p H ⟨sp, e, 56⟩ s.mem (sp + word 240) ((control.drop 1).take 32)
      (control.drop 33) (control.headD 0 &&& 1 == 1) (control.headD 0 &&& 0xfe) := by
  have frame := h.locals.frame
  obtain ⟨key, some_⟩ := item.controlKey (slots := 56) frame deep
    (show 56 ≤ 424 by decide) size
  have nodes := item.controlNodes (slots := 56) frame deep (show 56 ≤ 424 by decide) size limit
  have head := item.head (by omega)
  obtain ⟨r0, r3, r1, r7, r6, r8, r9, r10⟩ := regs
  have know (o w : Nat) (v : Word) (mem : (o, w, v) ∈ parts r x k) :
      readLE s.mem (sp + word o) w = v := h.locals.holds _ (sub _ mem)
  have shift (a b : Nat) : sp + word a + word b = sp + word (a + b) := by
    rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add]
  generalize readLE start c 8 = ptr at *
  generalize readLE start (c + 16) 8 = cap at *
  have copy := (know 264 8 x (by simp)).trans (know 320 8 x (by simp)).symm
  have b0 := know 320 1 (r 7 &&& 0xff) (by simp)
  have b1 := know 321 1 (r 6 &&& 0xff) (by simp)
  have first_ : readLE start ptr 1 = (start ptr).zeroExtend 64 := by simp [readLE]
  refine {
    source := .slot frame deep (by decide) (show 240 + 56 ≤ 424 by decide)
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
  · rw [shift, shift, know 240 8 (r 0) (by simp), know 248 8 (r 3) (by simp),
      know 256 8 (r 1) (by simp), r0, r3, r1]
    exact key
  · rw [know 240 8 (r 0) (by simp), r0]
    exact some_
  · have byte := (readLE_byte s.mem (sp + word 264) (i := 0) (w := 8) (by decide)
      (by decide)).symm.trans ((congrArg (fun w : Word => (w >>> (8 * 0)).truncate 8) copy).trans
        (readLE_byte s.mem (sp + word 320) (by decide) (by decide)))
    rw [shift, shift] at byte
    rw [shift, byte, ← low_byte b0, r7, first_, ← head]
    generalize control.headD 0 = b
    bv_decide
  · have byte := (readLE_byte s.mem (sp + word 264) (i := 1) (w := 8) (by decide)
      (by decide)).symm.trans ((congrArg (fun w : Word => (w >>> (8 * 1)).truncate 8) copy).trans
        (readLE_byte s.mem (sp + word 320) (by decide) (by decide)))
    rw [shift, shift] at byte
    rw [shift, byte, ← low_byte b1, r6, first_, ← head]
    generalize control.headD 0 = b
    bv_decide
  · rw [shift, shift, shift, know 272 8 (r 8) (by simp), know 280 8 (r 9) (by simp),
      know 288 8 (r 10) (by simp), r8, r9, r10]
    exact nodes

end BtcLean.Impl.ISA.X86.WitnessTree
