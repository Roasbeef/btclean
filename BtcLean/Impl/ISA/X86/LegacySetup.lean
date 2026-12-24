import BtcLean.Impl.ISA.X86.ExecuteSigningCopy
import BtcLean.Impl.ISA.X86.GoHeader
import BtcLean.Impl.ISA.X86.LegacyOpening

/-!
  # From the filtered script to the first edit in calcSignatureHash on x86-64

  Checked claims:
  * The routine saves the filtered script and asks for a copy of the
    transaction.
  * It moves the header of the copy to its working area and enters the first
    loop with the counter zero.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap ins outs : Word}
  {kind version time : BitVec 32} {depth index numIn numOut cost : Nat} {I : Word → Prop}
  {start mem : Memory} {s : State}

/-- The filtered script, the base type and the arguments. -/
abbrev script (ptr len cap link tx : Word) (kind : BitVec 32) (index : Nat) : Fields :=
  (128, 8, ptr) :: (56, 8, len) :: (48, 8, cap) :: (44, 4, (kind &&& 31).zeroExtend 64) ::
    args link tx kind index

/-- The routine saves the script and asks for the copy. -/
theorem askCopy (h : Kept p H layout sp g depth I start mem
      ((44, 4, (kind &&& 31).zeroExtend 64) :: args link tx kind index) cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 117) sp g s) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start mem
        (script (s.regs 0) (s.regs 3) (s.regs 1) link tx kind index) cost q ∧
      Enters btcdAMD64ShallowCopyTxBase (here + 148) sp g q u ∧ u.regs 0 = tx := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_store user code h text run 128 8 (s.regs 0) rfl
  go_store user code h text run 56 8 (s.regs 3) rfl
  go_store user code h text run 48 8 (s.regs 1) rfl
  go_forget h (script (s.regs 0) (s.regs 3) (s.regs 1) link tx kind index)
  have txAt : readLE _ (sp + 280) 8 = tx := h.holds (280, 8, tx) (by field_mem)
  go_step text run [txAt]
  exact ⟨h.get user 280 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The header of the edited copy. -/
abbrev work (ins outs lenIn capIn lenOut capOut : Word) (version time : BitVec 32) : Fields :=
  [(64, 4, version.zeroExtend 64), (72, 8, ins), (80, 8, lenIn), (88, 8, capIn),
    (96, 8, outs), (104, 8, lenOut), (112, 8, capOut), (120, 4, time.zeroExtend 64)]

/-- The routine stores the registers of the copy. -/
private theorem header (h : Kept p H layout sp g depth I start mem
      (script ptr len cap link tx kind index) cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (run : Runs (here + 148) sp g s) (r0 : s.regs 0 = version.zeroExtend 64)
    (r3 : s.regs 3 = ins) (r1 : s.regs 1 = word numIn) (r7 : s.regs 7 = word numIn)
    (r6 : s.regs 6 = outs) (r8 : s.regs 8 = word numOut) (r9 : s.regs 9 = word numOut)
    (r10 : s.regs 10 = time.zeroExtend 64) :
    CheckedArrives p s fun u => Runs (here + 211) sp g u ∧
      Kept p H layout sp g depth I start mem
        ([(136, 4, version.zeroExtend 64), (144, 8, ins), (152, 8, word numIn),
          (160, 8, word numIn), (168, 8, outs), (176, 8, word numOut), (184, 8, word numOut),
          (192, 4, time.zeroExtend 64)] ++ script ptr len cap link tx kind index) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  go_half user code h text 136 version
  go_store user code h text run 144 8 ins r3
  go_store user code h text run 152 8 (word numIn) r1
  go_store user code h text run 160 8 (word numIn) r7
  go_store user code h text run 168 8 outs r6
  go_store user code h text run 176 8 (word numOut) r8
  go_store user code h text run 184 8 (word numOut) r9
  go_step text 211 run [r10]
  go_half user code h text 192 time
  go_forget h ([(136, 4, version.zeroExtend 64), (144, 8, ins), (152, 8, word numIn),
    (160, 8, word numIn), (168, 8, outs), (176, 8, word numOut), (184, 8, word numOut),
    (192, 4, time.zeroExtend 64)] ++ script ptr len cap link tx kind index)
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h⟩

/-- The routine moves the header to its working area and enters the first
loop. -/
theorem setup (h : Kept p H layout sp g depth I start mem
      (script ptr len cap link tx kind index) cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (run : Runs (here + 148) sp g s) (r0 : s.regs 0 = version.zeroExtend 64)
    (r3 : s.regs 3 = ins) (r1 : s.regs 1 = word numIn) (r7 : s.regs 7 = word numIn)
    (r6 : s.regs 6 = outs) (r8 : s.regs 8 = word numOut) (r9 : s.regs 9 = word numOut)
    (r10 : s.regs 10 = time.zeroExtend 64) :
    CheckedArrives p s fun u => Runs (here + 300) sp g u ∧ u.regs 0 = 0 ∧ u.regs 2 = word numIn ∧
      u.regs 6 = len ∧ u.regs 8 = ptr ∧ u.regs 9 = cap ∧ u.regs 10 = word index ∧
      Kept p H layout sp g depth I start mem
        (work ins outs (word numIn) (word numIn) (word numOut) (word numOut) version time ++
          script ptr len cap link tx kind index) cost u.mem := by
  refine arrives_bind (header h code user run r0 r3 r1 r7 r6 r8 r9 r10) fun t ⟨run, h⟩ => ?_
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have up (k : Word) : sp - 8 + k = sp + (k - 8) := by bv_decide
  refine arrives_bind (from_pc run.pc (Execute.signingCopyStart (sp := sp - 8) text ex
    (by rw [run.stack, BitVec.sub_add_cancel]))) ?_
  rintro v ⟨vpc, v4, -, v14, -, v46, v47, v2, v6, vmem⟩
  rw [up] at v2 v6
  have apart : BtcLean.Impl.Btcd.RiscV.DisjointRead (sp + 64) 64 (sp + 136) 64 :=
    .atOffsets sp (by decide)
  refine arrives_bind (from_pc vpc (Execute.signingCopy (vmem ▸ text) ex apart
    (h.get user 136 64 (by decide)) (h.grant user 64 64 (by decide)) v6 v2)) ?_
  rintro w ⟨wpc, w4, -, w14, -, w46, w47, wmem⟩
  rw [vmem] at wmem
  have h := h.transfer (src := 136) (dst := 64) (size := 8)
    [(0, 4, version.zeroExtend 64), (8, 8, ins), (16, 8, word numIn), (24, 8, word numIn),
      (32, 8, outs), (40, 8, word numOut), (48, 8, word numOut), (56, 4, time.zeroExtend 64)]
    wmem (by decide) (of_decide_eq_true rfl) (by decide) (by moved_mem)
  go_forget h (work ins outs (word numIn) (word numIn) (word numOut) (word numOut) version time ++
    script ptr len cap link tx kind index)
  have run : Runs (here + 262) sp g w := ⟨wpc, w4.trans (v4.trans (BitVec.sub_add_cancel _ _)),
    w14.trans (v14.trans run.thread), w46.trans (v46.trans run.low),
    w47.trans (v47.trans run.high)⟩
  have text := code.now h.frame
  dsimp only at text
  refine from_pc run.pc ?_
  go_step text 300 run [known% h 80 8 (word numIn), known% h 56 8 len, known% h 128 8 ptr,
    known% h 48 8 cap, known% h 288 8 (word index)]
  exact ⟨h.get user 80 8 (by decide), h.get user 56 8 (by decide), h.get user 128 8 (by decide),
    h.get user 48 8 (by decide), h.get user 288 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl, rfl, rfl,
    rfl, h⟩

end BtcLean.Impl.ISA.X86.Legacy
