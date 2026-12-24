import BtcLean.Impl.ISA.X86.ExecuteSigningAnyone
import BtcLean.Impl.ISA.X86.ExecuteSigningAnyoneBounds
import BtcLean.Impl.ISA.X86.ExecuteSigningLimit
import BtcLean.Impl.ISA.X86.ExecuteSigningSplit
import BtcLean.Impl.ISA.X86.LegacySetup
import BtcLean.Impl.ISA.X86.LegacyWorking

/-!
  # The branches between the edit loops of calcSignatureHash on x86-64

  Checked claims:
  * The base type selects the loop for SIGHASH_NONE, the loop for
    SIGHASH_SINGLE, or no loop.
  * SIGHASH_NONE drops all outputs. SIGHASH_SINGLE keeps the outputs up to the
    signed index.
  * SIGHASH_ANYONECANPAY keeps only the signed input.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap ins outs : Word}
  {version time : BitVec 32} {method : UInt8} {depth index numIn numOut cost : Nat}
  {I : Word → Prop} {start mem : Memory} {l : Fields} {s : State}

/-- The hash type as the routine keeps it. -/
abbrev kindOf (method : UInt8) : BitVec 32 := method.toBitVec.zeroExtend 32

/-- The base type is two exactly for SIGHASH_NONE. -/
theorem kind_none (method : UInt8) :
    (kindOf method &&& 31).zeroExtend 64 = (2 : Word) ↔ isNone method.toUInt32 = true := by
  simp only [isNone, baseType, beq_iff_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and,
    UInt8.toBitVec_toUInt32]
  bv_decide

/-- The base type is three exactly for SIGHASH_SINGLE. -/
theorem kind_single (method : UInt8) :
    (kindOf method &&& 31).zeroExtend 64 = (3 : Word) ↔ isSingle method.toUInt32 = true := by
  simp only [isSingle, baseType, beq_iff_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and,
    UInt8.toBitVec_toUInt32]
  bv_decide

/-- The routine looks at the base type. -/
theorem split (h : Kept p H layout sp g depth I start mem l cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (known : (44, 4, (kindOf method &&& 31).zeroExtend 64) ∈ l)
    (run : Runs (here + 443) sp g s) :
    CheckedArrives p s fun u => Runs (here + if isNone method.toUInt32 then 458 else
        if isSingle method.toUInt32 then 485 else 521) sp g u ∧
      u.regs 10 = s.regs 10 ∧ u.mem = s.mem := by
  have mode : readLE s.mem (sp - 8 + 52) 4 = (kindOf method &&& 31).zeroExtend 64 := by
    rw [above]
    exact h.holds _ known
  refine arrives_mono (from_pc run.pc (Execute.signingSplit (sp := sp - 8) (r := s.regs)
    (f := s.flags) (fs := s.fsBase) (m := s.mem) (mode := (kindOf method &&& 31).zeroExtend 64)
    (code.now h.frame) code.1 (lowerRead h user deep)
    (by rw [run.stack, BitVec.sub_add_cancel]) (by rw [mode]; simp [resize]))) ?_
  rintro u ⟨upc, u4, -, u14, -, u46, u47, u10, umem⟩
  simp only [kind_none, kind_single] at upc
  exact ⟨run.next upc ⟨u4, u14, u46, u47⟩, u10, umem⟩

/-- SIGHASH_NONE drops all outputs and enters its loop. -/
theorem dropOutputs {lenIn capIn capOut : Word} (h : Kept p H layout sp g depth I start mem
      (work ins outs lenIn capIn (word numOut) capOut version time ++
        script ptr len cap link tx (kindOf method) index) cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (run : Runs (here + 458) sp g s) :
    CheckedArrives p s fun u => Runs (here + 897) sp g u ∧ u.regs 0 = 0 ∧ u.regs 1 = lenIn ∧
      u.regs 10 = s.regs 10 ∧ Kept p H layout sp g depth I start mem
        (work ins outs lenIn capIn (word 0) capOut version time ++
          script ptr len cap link tx (kindOf method) index) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  go_forget h ([(64, 4, version.zeroExtend 64), (72, 8, ins), (80, 8, lenIn), (88, 8, capIn),
    (96, 8, outs), (112, 8, capOut), (120, 4, time.zeroExtend 64)] ++
    script ptr len cap link tx (kindOf method) index)
  refine from_pc run.pc ?_
  go_store user code h text run 104 8 (word 0) rfl
  go_forget h (work ins outs lenIn capIn (word 0) capOut version time ++
    script ptr len cap link tx (kindOf method) index)
  go_step text 897 run [known% h 80 8 lenIn]
  exact ⟨h.get user 80 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl, h⟩

/-- SIGHASH_SINGLE keeps the outputs up to the signed index and enters its
loop. -/
theorem keepOutputs {lenIn capIn lenOut : Word} (h : Kept p H layout sp g depth I start mem
      (work ins outs lenIn capIn lenOut (word numOut) version time ++
        script ptr len cap link tx (kindOf method) index) cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (run : Runs (here + 485) sp g s) (r10 : s.regs 10 = word index) (inside : index < numOut)
    (few : numOut < 2 ^ 63) :
    CheckedArrives p s fun u => Runs (here + 736) sp g u ∧ u.regs 0 = 0 ∧
      u.regs 10 = word index ∧ Kept p H layout sp g depth I start mem
        (work ins outs lenIn capIn (word (index + 1)) (word numOut) version time ++
          script ptr len cap link tx (kindOf method) index) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have next : word index + 1 = word (index + 1) := by
    rw [word, word, BitVec.ofNat_add]
    rfl
  refine from_pc run.pc ?_
  go_step text run [known% h 112 8 (word numOut), r10]
  refine ⟨h.get user 112 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    have left : (word numOut).toNat = numOut := Nat.mod_eq_of_lt (by omega)
    have right : (word (index + 1)).toNat = index + 1 := Nat.mod_eq_of_lt (by omega)
    erw [next, left, right]
    simpa using inside)]
  go_forget h ([(64, 4, version.zeroExtend 64), (72, 8, ins), (80, 8, lenIn), (88, 8, capIn),
    (96, 8, outs), (112, 8, word numOut), (120, 4, time.zeroExtend 64)] ++
    script ptr len cap link tx (kindOf method) index)
  go_step text run [r10]
  go_put user code h text 104 8 (word (index + 1)) next
  go_forget h (work ins outs lenIn capIn (word (index + 1)) (word numOut) version time ++
    script ptr len cap link tx (kindOf method) index)
  go_step text 736 run []
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, r10, h⟩

/-- SIGHASH_ANYONECANPAY keeps only the signed input. -/
theorem isolate {lenOut capOut : Word} (h : Kept p H layout sp g depth I start mem
      (work ins outs (word numIn) (word numIn) lenOut capOut version time ++
        script ptr len cap link tx (kindOf method) index) cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 521) sp g s) (r10 : s.regs 10 = word index)
    (inside : index < numIn) (few : numIn < 2 ^ 63) :
    CheckedArrives p s fun u => Runs (here + 593) sp g u ∧ ∃ capIn, Kept p H layout sp g depth I
      start mem (work (if anyoneCanPay method.toUInt32 then ins + word (8 * index) else ins) outs
          (if anyoneCanPay method.toUInt32 then 1 else word numIn) capIn lenOut capOut version
          time ++ script ptr len cap link tx (kindOf method) index) cost u.mem := by
  have kind : readLE s.mem (sp - 8 + 280) 4 = (kindOf method).zeroExtend 64 := by
    rw [above]
    exact h.holds (272, 4, _) (by field_mem)
  have low : sp - 8 + 8 = sp := BitVec.sub_add_cancel _ _
  refine arrives_bind (from_pc run.pc (Execute.signingAnyone (sp := sp - 8) (r := s.regs)
    (f := s.flags) (fs := s.fsBase) (m := s.mem) (method := method) (code.now h.frame) code.1
    (by rw [run.stack, low]) (lowerRead h user deep) (by rw [kind, low_half]))) ?_
  rintro t ⟨tpc, t4, -, t14, -, t46, t47, t10, tmem⟩
  rw [← tmem] at h
  have run := run.next tpc ⟨t4, t14, t46, t47⟩
  rw [r10] at t10
  generalize anyoneCanPay method.toUInt32 = one at run ⊢
  cases one with
  | false =>
    exact ⟨by rw [run.pc]; exact (code.1.2 593 (by decide +kernel)).1, t, .refl, run, _, h⟩
  | true =>
    simp only [↓reduceIte] at run ⊢
    have ex := code.1
    have text := code.now h.frame
    dsimp only at text ex
    have left : (word numIn).toNat = numIn := Nat.mod_eq_of_lt (by omega)
    have right : (word index).toNat = index := Nat.mod_eq_of_lt (by omega)
    have next : (word index + 1).toNat = index + 1 := by
      rw [show word index + 1 = word (index + 1) from by rw [word, word, BitVec.ofNat_add]; rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have count : readLE t.mem (sp - 8 + 96) 8 = word numIn := by
      rw [above]
      exact h.holds (88, 8, _) (by field_mem)
    have base : readLE t.mem (sp - 8 + 80) 8 = ins := by
      rw [above]
      exact h.holds (72, 8, _) (by field_mem)
    refine arrives_bind (from_pc run.pc (Execute.signingAnyoneBounds (sp := sp - 8) (r := t.regs)
      (f := t.flags) (fs := t.fsBase) (m := t.mem) text ex (by rw [run.stack, low])
      (lowerRead h user deep) (by rw [t10, count, next, left]; exact inside)
      (by rw [t10, next, right]; omega))) ?_
    rintro v ⟨vpc, v4, -, v14, -, v46, v47, v10, v3, v2, vmem⟩
    rw [← vmem] at h
    have run := run.next vpc ⟨v4, v14, v46, v47⟩
    rw [base, t10, show (8 : Word) * word index = word (8 * index) by
      rw [word, word, BitVec.ofNat_mul]; rfl] at v3
    have text := code.now h.frame
    dsimp only at text
    go_forget h ([(64, 4, version.zeroExtend 64), (96, 8, outs), (104, 8, lenOut),
      (112, 8, capOut), (120, 4, time.zeroExtend 64)] ++
      script ptr len cap link tx (kindOf method) index)
    refine from_pc run.pc ?_
    go_store user code h text run 72 8 (ins + word (8 * index)) v3
    go_store user code h text run 80 8 1 rfl
    go_step text 593 run []
    go_put user code h text 88 8 (v.regs 2) rfl
    go_forget h (work (ins + word (8 * index)) outs 1 (v.regs 2) lenOut capOut version time ++
      script ptr len cap link tx (kindOf method) index)
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, _, h⟩

end BtcLean.Impl.ISA.X86.Legacy
