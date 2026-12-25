import BtcLean.Impl.ISA.RV64.EnginePushSuccess
import BtcLean.Impl.ISA.RV64.ExecutePushFields

/-!
  # The engine that the constructor returns for a P2SH spend on RV64

  Checked claims:
  * The fields that Execute reads first are zero or come from the arguments of
    the constructor. Only the P2SH mark is set.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old vm pair script len cap main alt : Word} {s : State}

/-- The zero fields of the new engine. -/
theorem _root_.BtcLean.Impl.ISA.RV64.NewEngine.HashSuccess.zeros
    (h : HashSuccess p live old vm pair m r script len cap main alt s) :
    readLE s.mem (vm + 80) 2 = 0 ∧ readLE s.mem (vm + 432) 8 = 0 ∧
    readLE s.mem (vm + 160) 8 = 0 ∧ readLE s.mem (vm + 376) 8 = 0 ∧
    readLE s.mem (vm + 392) 8 = 0 ∧ readLE s.mem (vm + 424) 8 = 0 ∧
    readLE s.mem (vm + 360) 8 = 0 ∧ readLE s.mem (vm + 312) 1 = 0 ∧
    readLE s.mem (vm + 328) 8 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [data.bytes.read, mark, completed, txCopy, List.foldl_cons,
    List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores,
    scriptsModel, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field,
    Scan.read_eight]
  unfold assigned
  split <;> simp (disch := decide) only [NewEngine.fields, BitVec.ofNat_eq_ofNat,
    DisjointRead.read_field]
  all_goals simp [readLE]

/-- The arguments in the new engine. -/
theorem _root_.BtcLean.Impl.ISA.RV64.NewEngine.HashSuccess.arguments
    (h : HashSuccess p live old vm pair m r script len cap main alt s) :
    readLE s.mem (vm + 0) 4 = ((r 15).truncate 32).zeroExtend 64 ∧
    readLE s.mem (vm + 88) 8 = r 16 ∧
    ∀ k : Fin 8, readLE s.mem (vm + word (8 + 8 * k.val)) 8 =
      readLE m (r 13 + BitVec.ofNat 64 (8 * k.val)) 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [data.bytes.read 0 4 (by decide)]
    simp (disch := decide) only [mark, completed, txCopy, List.foldl_cons, List.foldl_nil,
      tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
    simpa using stacksModel_flags vm pair len r main alt
  · simp (disch := decide) only [data.bytes.read, mark, completed, txCopy, List.foldl_cons,
      List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores,
      scriptsModel, BitVec.reduceAdd, DisjointRead.read_field]
    unfold assigned
    split <;> simp (disch := decide) only [NewEngine.fields, DisjointRead.read_field,
      Scan.read_eight]
  · intro k
    fin_cases k <;>
    · simp (disch := decide) only [word, data.bytes.read, mark, completed, txCopy, List.foldl_cons,
        List.foldl_nil, DisjointRead.read_field, Scan.read_eight, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]

/-- The push fields for a nonempty unlocking script. -/
theorem _root_.BtcLean.Impl.ISA.RV64.NewEngine.HashSuccess.pushFields
    (h : HashSuccess p live old vm pair m r script len cap main alt s) (some_ : len ≠ 0) :
    PushFields s.mem vm 0 := by
  obtain ⟨list, index, -, -⟩ := h.headers
  obtain ⟨-, -, -, -, -, f424, f360, f312, f328⟩ := h.zeros
  rw [ite_eq_right some_] at index
  exact ⟨index, by simpa [BitVec.add_assoc, scriptCount] using list.2.1, f424, f360, f312, f328⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
