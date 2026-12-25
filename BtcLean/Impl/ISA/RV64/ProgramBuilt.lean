import BtcLean.Impl.ISA.RV64.EngineProgram
import BtcLean.Impl.ISA.RV64.ExecutePushFields

/-!
  # The engine that the constructor returns for a witness program on RV64

  Checked claims:
  * The fields that Execute reads first are zero or come from the arguments of
    the constructor. The engine holds the program, the caches and the amount.
  * The tokenizer is at the start of the locking script.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State}
  {old vm pair script cap main alt ver ptr n k q len most : Word} {s : State}

/-- The constructor returned the engine for a witness program with version
`ver`, whose `n` bytes are at `ptr`. The slice of spent outputs is `q`, `len`
and `most`. -/
def BuiltWith (p : Permissions) (live : Word → Prop) (old vm pair : Word) (m : Memory)
    (r : Nat → Word) (script cap main alt ver ptr n k q len most : Word) (s : State) : Prop :=
  SuccessWith (programEngineWith m vm pair r main alt ver ptr n k q len most)
    p live old vm pair m r script 0 cap main alt s

/-- The constructor returned the engine without a list of spent outputs. -/
abbrev Built (p : Permissions) (live : Word → Prop) (old vm pair : Word) (m : Memory)
    (r : Nat → Word) (script cap main alt ver ptr n k : Word) (s : State) : Prop :=
  BuiltWith p live old vm pair m r script cap main alt ver ptr n k 0 0 0 s

/-- The zero fields of the new engine. -/
theorem BuiltWith.zeros
    (h : BuiltWith p live old vm pair m r script cap main alt ver ptr n k q len most s) :
    readLE s.mem (vm + 80) 2 = 0 ∧ readLE s.mem (vm + 432) 8 = 0 ∧
    readLE s.mem (vm + 160) 8 = 0 ∧ readLE s.mem (vm + 376) 8 = 0 ∧
    readLE s.mem (vm + 82) 1 = 0 ∧ readLE s.mem (vm + 424) 8 = 0 ∧
    readLE s.mem (vm + 360) 8 = 0 ∧ readLE s.mem (vm + 312) 1 = 0 ∧
    readLE s.mem (vm + 328) 8 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [data.bytes.read, programEngineWith, withOutputs, programModel,
    programStacks,
    BuildWitness.stored, txCopy, List.foldl_cons, List.foldl_nil, tokenizer, tokenFields,
    stacksModel, mainModel, stackStores, scriptsModel, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    DisjointRead.read_field, Scan.read_eight]
  unfold assigned
  split <;> simp (disch := decide) only [NewEngine.fields, BitVec.ofNat_eq_ofNat,
    DisjointRead.read_field]
  all_goals simp [readLE]

/-- The arguments in the new engine. -/
theorem BuiltWith.arguments
    (h : BuiltWith p live old vm pair m r script cap main alt ver ptr n k q len most s) :
    readLE s.mem (vm + 0) 4 = ((r 15).truncate 32).zeroExtend 64 ∧
    readLE s.mem (vm + 72) 8 = r 14 ∧ readLE s.mem (vm + 88) 8 = r 16 ∧
    readLE s.mem (vm + 96) 8 = r 17 ∧ readLE s.mem (vm + 416) 8 = r 8 ∧
    ∀ k : Fin 8, readLE s.mem (vm + word (8 + 8 * k.val)) 8 =
      readLE m (r 13 + BitVec.ofNat 64 (8 * k.val)) 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [data.bytes.read 0 4 (by decide)]
    simp (disch := decide) only [programEngineWith, withOutputs, programModel, programStacks,
      BuildWitness.stored, txCopy, List.foldl_cons, List.foldl_nil, tokenizer, tokenFields,
      DisjointRead.read_field]
    simpa using stacksModel_flags vm pair 0 r main alt
  · simp (disch := decide) only [data.bytes.read, programEngineWith, withOutputs, programModel,
      DisjointRead.read_field, Scan.read_eight]
  iterate 3
    simp (disch := decide) only [data.bytes.read, programEngineWith, withOutputs, programModel,
    programStacks,
      BuildWitness.stored, txCopy, List.foldl_cons, List.foldl_nil, tokenizer, tokenFields,
      stacksModel, mainModel, stackStores, scriptsModel, BitVec.reduceAdd, DisjointRead.read_field]
    unfold assigned
    split <;> simp (disch := decide) only [NewEngine.fields, DisjointRead.read_field,
      Scan.read_eight]
  intro k
  fin_cases k <;>
  · simp (disch := decide) only [word, data.bytes.read, programEngineWith, withOutputs, programModel,
      txCopy,
      List.foldl_cons, List.foldl_nil, DisjointRead.read_field, Scan.read_eight, Nat.reduceMul,
      Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]

/-- The engine holds the witness program. -/
theorem BuiltWith.found
    (h : BuiltWith p live old vm pair m r script cap main alt ver ptr n k q len most s) :
    readLE s.mem (vm + 384) 8 = ver ∧ readLE s.mem (vm + 392) 8 = ptr ∧
    readLE s.mem (vm + 400) 8 = n ∧ readLE s.mem (vm + 408) 8 = k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [data.bytes.read]
  exact programEngine_program m vm pair r main alt ver ptr n k q len most

/-- The list of spent outputs is the answer of the lookup. -/
theorem BuiltWith.lookup
    (h : BuiltWith p live old vm pair m r script cap main alt ver ptr n k q len most s) :
    readLE s.mem (vm + 104) 8 = q ∧ readLE s.mem (vm + 112) 8 = len ∧
      readLE s.mem (vm + 120) 8 = most := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [data.bytes.read, programEngineWith, withOutputs, programModel,
    DisjointRead.read_field, Scan.read_eight, and_self]

/-- The script list and the two empty stacks. -/
theorem BuiltWith.headers
    (h : BuiltWith p live old vm pair m r script cap main alt ver ptr n k q len most s) :
    SliceAt s.mem (vm + 128) pair 2 2 ∧ readLE s.mem (vm + 152) 8 = 1 ∧
    SliceAt s.mem (vm + 288) main 0 1003 ∧ SliceAt s.mem (vm + 320) alt 0 1000 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, data.bytes.read, programEngineWith,
    withOutputs, programModel, programStacks, BuildWitness.stored, txCopy, List.foldl_cons,
    List.foldl_nil, tokenizer, tokenFields, DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc, ite_true] using stacksModel_headers vm pair 0 r main alt

/-- The tokenizer is at the start of the locking script. -/
theorem BuiltWith.fresh
    (h : BuiltWith p live old vm pair m r script cap main alt ver ptr n k q len most s) :
    Scan.Fresh s.mem (vm + 176) (r 10) (r 11) (r 12) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [Scan.Fresh, BitVec.add_assoc, data.bytes.read, programEngineWith,
    withOutputs, programModel, txCopy, List.foldl_cons, List.foldl_nil, DisjointRead.read_field]
  simpa only [Scan.Fresh, BitVec.add_assoc] using
    tokenizer_fresh (programStacks vm pair 0 r main alt ver ptr n k) vm (r 10) (r 11) (r 12)

/-- The fields that a push reads. The engine is at the locking script. -/
theorem BuiltWith.pushFields
    (h : BuiltWith p live old vm pair m r script cap main alt ver ptr n k q len most s) :
    PushFields s.mem vm 1 := by
  obtain ⟨list, index, -, -⟩ := h.headers
  obtain ⟨-, -, -, -, -, f424, f360, f312, f328⟩ := h.zeros
  exact ⟨index, by simpa [BitVec.add_assoc, scriptCount] using list.2.1, f424, f360, f312, f328⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
