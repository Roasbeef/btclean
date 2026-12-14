import BtcLean.Impl.ISA.X86.EnginePushParsed
import BtcLean.Impl.ISA.X86.EngineSuccess

/-!
  # The P2SH marker in the x86-64 constructor byte model

  The linked constructor sets a single byte at offset 82 before
  parsing the two scripts. Every later engine store misses that
  byte, so the final model is the ordinary completed engine with
  its marker set.

  Checked claims:
  * A marked engine agrees byte for byte with the initialized
    field model after the one-byte store.
  * Assignment, stack installation, tokenizer initialization,
    transaction copy and index installation commute with the marker.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE)
open BtcLean.Impl.ISA.RV64.NewEngine (EngineBytes assigned stackStores tokenizer tokenFields txCopy)

set_option maxRecDepth 32768

variable {heap : Memory} {vm : Word} {r : Nat → Word}

/-- The marked engine agrees on all 440 bytes with the initialized
field model after setting its P2SH marker. -/
theorem Marked.bytes (h : Marked heap vm r) :
    EngineBytes vm (mark (fields (fun _ => 0) vm r) vm) heap := by
  obtain ⟨before, init, same⟩ := h
  intro off fits
  have eq := same off 1 (by omega)
  rw [readByte, readByte] at eq
  refine Eq.trans ?_ (init.bytes.store 1 (vm + 82) 1 off fits)
  simpa [mark, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

private theorem store_mark (m : Memory) (vm off value : Word) (n : Nat)
    (apart : n ≤ ((82 : Word) - off).toNat) :
    storeLE n (mark m vm) (vm + off) value = mark (storeLE n m (vm + off) value) vm := by
  funext a
  by_cases hit : a = vm + 82
  · subst a
    have outside : n ≤ (vm + 82 - (vm + off)).toNat := by
      rw [← BitVec.sub_sub, BitVec.add_comm vm, BitVec.add_sub_cancel]
      exact apart
    simp only [mark, storeLE, ite_eq_right (Nat.not_lt.mpr outside)]
  have outside : ¬ (a - (vm + 82)).toNat < 1 := by
    intro lt
    apply hit
    have eq : a - (vm + 82) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_zero]
      omega
    rw [← BitVec.sub_add_cancel a (vm + 82), eq, BitVec.zero_add]
  simp only [mark, storeLE, ite_eq_right outside]

/-- Script assignment preserves the P2SH marker for either starting index. -/
theorem assigned_mark (m : Memory) (vm pair len : Word) :
    assigned (mark m vm) vm pair len = mark (assigned m vm pair len) vm := by
  unfold assigned
  split <;> simp (disch := decide) only [store_mark]

/-- Installing both stack headers preserves the P2SH marker. -/
theorem stacks_mark (vm pair len : Word) (r : Nat → Word) (main alt : Word) :
    stackStores (stackStores (mark (scriptsModel vm pair len r) vm) vm 288 main 1003)
      vm 320 alt 1000 = mark (stacksModel vm pair len r main alt) vm := by
  simp (disch := decide) only [stacksModel, mainModel, stackStores, store_mark]

/-- The tokenizer, transaction and selected input stores on a marked
engine produce exactly the marked version of the completed byte model. -/
theorem completed_mark (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) :
    storeLE 8 (txCopy m (tokenizer (mark (stacksModel vm pair len r main alt) vm)
      vm (if len = 0 then r 0 else script) (if len = 0 then r 3 else len)
        (if len = 0 then r 1 else cap)) vm (r 7)) (vm + 72) (r 6) =
      mark (completed m vm pair script len cap r main alt) vm := by
  simp (disch := decide) only [completed, tokenModel, tokenizer, tokenFields,
    txCopy, List.foldl_cons, List.foldl_nil, store_mark]

end BtcLean.Impl.ISA.X86.NewEngine
