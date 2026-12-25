import BtcLean.Impl.ISA.RV64.EngineProgram
import BtcLean.Impl.ISA.RV64.EnginePushComplete

/-!
  # The fields of a new engine on RV64

  NewEngine returns the same kind of engine for every output script. Only the
  P2SH mark and the words of a witness program differ. The script loop reads many
  fields of this engine before it writes them. This module lists their values.

  Checked claims:
  * The engine for two scripts without a witness program holds these values, with
    and without the P2SH mark.
  * The engine for a native witness program holds them, and also the version and
    the slice of the program.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The values in a new engine at `vm`. The registers `r` and the memory `m` belong
to the call of NewEngine. The engine has a P2SH mark if `hash` is set. The words
`g` are the version, the address, the length and the capacity of the witness
program, and they are zero if there is none. -/
structure Fields (m : Memory) (r : Nat → Word) (vm pair script len cap main alt : Word)
    (hash : Bool) (g : Fin 4 → Word) (heap : Memory) : Prop where
  /-- The fields that start at zero. -/
  zeros : readLE heap (vm + 80) 2 = 0 ∧ readLE heap (vm + 168) 8 = 0 ∧
    readLE heap (vm + 312) 1 = 0 ∧ readLE heap (vm + 344) 1 = 0 ∧
    readLE heap (vm + 352) 8 = 0 ∧ readLE heap (vm + 360) 8 = 0 ∧
    readLE heap (vm + 368) 8 = 0 ∧ readLE heap (vm + 376) 8 = 0 ∧
    readLE heap (vm + 424) 8 = 0 ∧ readLE heap (vm + 432) 8 = 0
  /-- The flags. -/
  flags : readLE heap (vm + 0) 4 = ((r 15).truncate 32).zeroExtend 64
  /-- The index of the input. -/
  index : readLE heap (vm + 72) 8 = r 14
  /-- The copy of the transaction header. -/
  tx : ∀ k : Fin 8, readLE heap (vm + word (8 + 8 * k.val)) 8 =
    readLE m (r 13 + BitVec.ofNat 64 (8 * k.val)) 8
  /-- The signature cache, the cached hashes and the amount of the spent output. -/
  caches : readLE heap (vm + 88) 8 = r 16 ∧ readLE heap (vm + 96) 8 = r 17 ∧
    readLE heap (vm + 416) 8 = r 8
  /-- The tokenizer is at the start of the first script that is not empty. -/
  fresh : Scan.Fresh heap (vm + 176) (if len = 0 then r 10 else script)
    (if len = 0 then r 11 else len) (if len = 0 then r 12 else cap)
  /-- The list of the two scripts, and the index of the first script. -/
  list : SliceAt heap (vm + 128) pair 2 2 ∧
    readLE heap (vm + 152) 8 = if len = 0 then 1 else 0
  /-- The two empty stacks. -/
  empty : SliceAt heap (vm + 288) main 0 1003 ∧ SliceAt heap (vm + 320) alt 0 1000
  /-- The P2SH mark. -/
  mark : readLE heap (vm + 82) 1 = bif hash then 1 else 0
  /-- The words of the witness program. -/
  program : ∀ k : Fin 4, readLE heap (vm + word (384 + 8 * k.val)) 8 = g k

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m heap : Memory}
  {r : Nat → Word} {sp vm pair script len cap main alt ver ptr n c : Word} {s : State} {hash : Bool}
  {g : Fin 4 → Word} {model : Memory}

/-- A memory with the same engine holds the same fields. -/
theorem Fields.same (h : Fields m r vm pair script len cap main alt hash g model)
    (bytes : EngineBytes vm model heap) :
    Fields m r vm pair script len cap main alt hash g heap where
  zeros := by simpa (disch := decide) only [bytes.read] using h.zeros
  flags := (bytes.read 0 4 (by decide)).trans h.flags
  index := (bytes.read 72 8 (by decide)).trans h.index
  tx k := (bytes.read _ 8 (by have := k.isLt; simp [word]; omega)).trans (h.tx k)
  caches := by simpa (disch := decide) only [bytes.read] using h.caches
  fresh := by
    have := h.fresh
    simp only [Scan.Fresh, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [bytes.read] using this
  list := by
    have := h.list
    simp only [SliceAt, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [bytes.read] using this
  empty := by
    have := h.empty
    simp only [SliceAt, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [bytes.read] using this
  mark := (bytes.read 82 1 (by decide)).trans h.mark
  program k := (bytes.read _ 8 (by have := k.isLt; simp [word]; omega)).trans (h.program k)

/-- The last stores of the constructor, after both stacks. The engine `model` before
them may differ from the engine without a mark and a program in the mark and in the
words of the program. -/
theorem finished_holds
    (same : ∀ (off : Word) (k : Nat), off.toNat + k ≤ 440 →
      off.toNat + k ≤ 82 ∨ 83 ≤ off.toNat → off.toNat + k ≤ 384 ∨ 416 ≤ off.toNat →
      readLE model (vm + off) k = readLE (stacksModel vm pair len r main alt) (vm + off) k)
    (mark : readLE model (vm + 82) 1 = bif hash then 1 else 0)
    (program : ∀ k : Fin 4, readLE model (vm + word (384 + 8 * k.val)) 8 = g k) :
    Fields m r vm pair script len cap main alt hash g
      (storeLE 8 (txCopy m (tokenizer model vm (if len = 0 then r 10 else script)
        (if len = 0 then r 11 else len) (if len = 0 then r 12 else cap)) vm (r 13))
          (vm + 72) (r 14)) where
  zeros := by
    simp (disch := decide) only [txCopy, List.foldl_cons, List.foldl_nil, tokenizer, tokenFields,
      DisjointRead.read_field, BitVec.reduceAdd, same]
    simp (disch := decide) only [stacksModel, mainModel, stackStores, scriptsModel,
      BitVec.reduceAdd, DisjointRead.read_field]
    unfold assigned
    split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
    all_goals simp [readLE]
  flags := by
    simp (disch := decide) only [txCopy, List.foldl_cons, List.foldl_nil, tokenizer, tokenFields,
      DisjointRead.read_field, same]
    simpa using stacksModel_flags vm pair len r main alt
  index := by simp (disch := decide) only [Scan.read_eight]
  tx k := by
    fin_cases k <;>
      simp (disch := decide) only [word, txCopy, List.foldl_cons, List.foldl_nil,
        DisjointRead.read_field, Scan.read_eight, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  caches := by
    simp (disch := decide) only [txCopy, List.foldl_cons, List.foldl_nil, tokenizer, tokenFields,
      DisjointRead.read_field, BitVec.reduceAdd, same]
    simp (disch := decide) only [stacksModel, mainModel, stackStores, scriptsModel,
      BitVec.reduceAdd, DisjointRead.read_field]
    unfold assigned
    split <;> simp (disch := decide) only [fields, DisjointRead.read_field, Scan.read_eight,
      and_self]
  fresh := by
    simp (disch := decide) only [Scan.Fresh, txCopy, List.foldl_cons, List.foldl_nil,
      BitVec.add_assoc, DisjointRead.read_field]
    simpa only [Scan.Fresh, BitVec.add_assoc] using
      tokenizer_fresh model vm (if len = 0 then r 10 else script)
        (if len = 0 then r 11 else len) (if len = 0 then r 12 else cap)
  list := by
    simp (disch := decide) only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd,
      txCopy, List.foldl_cons, List.foldl_nil, tokenizer, tokenFields, DisjointRead.read_field,
      same]
    have := stacksModel_headers vm pair len r main alt
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at this
    exact ⟨this.1, this.2.1⟩
  empty := by
    simp (disch := decide) only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd,
      txCopy, List.foldl_cons, List.foldl_nil, tokenizer, tokenFields, DisjointRead.read_field,
      same]
    have := stacksModel_headers vm pair len r main alt
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at this
    exact this.2.2
  mark := by
    simp (disch := decide) only [txCopy, List.foldl_cons, List.foldl_nil, tokenizer, tokenFields,
      DisjointRead.read_field, BitVec.reduceAdd]
    exact mark
  program k := by
    rw [← program k]
    fin_cases k <;>
      simp (disch := decide) only [word, txCopy, List.foldl_cons, List.foldl_nil, tokenizer,
        tokenFields, BitVec.reduceAdd, DisjointRead.read_field, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat]

/-- Before the mark and the program, their fields are zero. -/
theorem stacks_blank : readLE (stacksModel vm pair len r main alt) (vm + 82) 1 = 0 ∧
    ∀ k : Fin 4, readLE (stacksModel vm pair len r main alt) (vm + word (384 + 8 * k.val)) 8 =
      0 := by
  refine ⟨?_, fun k => ?_⟩
  · simp (disch := decide) only [stacksModel, mainModel, stackStores, scriptsModel,
      BitVec.reduceAdd, DisjointRead.read_field]
    unfold assigned
    split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
    all_goals simp [readLE]
  fin_cases k <;>
  · simp (disch := decide) only [word, stacksModel, mainModel, stackStores, scriptsModel,
      BitVec.reduceAdd, DisjointRead.read_field, Nat.reduceMul, Nat.reduceAdd,
      BitVec.ofNat_eq_ofNat]
    unfold assigned
    split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
    all_goals simp [readLE]

/-- The engine for two scripts without a witness program and without the P2SH
mark. -/
theorem completed_holds :
    Fields m r vm pair script len cap main alt false (fun _ => 0)
      (completed m vm pair script len cap r main alt) :=
  finished_holds (fun _ _ _ _ _ => rfl) stacks_blank.1 stacks_blank.2

/-- The mark changes only its own field. -/
theorem Fields.marked (h : Fields m r vm pair script len cap main alt false g model) :
    Fields m r vm pair script len cap main alt true g (NewEngine.mark model vm) where
  zeros := by simpa (disch := decide) only [NewEngine.mark, DisjointRead.read_field] using h.zeros
  flags := by simpa (disch := decide) only [NewEngine.mark, DisjointRead.read_field] using h.flags
  index := by simpa (disch := decide) only [NewEngine.mark, DisjointRead.read_field] using h.index
  tx k := by
    rw [← h.tx k]
    fin_cases k <;> simp (disch := decide) only [NewEngine.mark, word, DisjointRead.read_field]
  caches := by simpa (disch := decide) only [NewEngine.mark, DisjointRead.read_field] using h.caches
  fresh := by
    have := h.fresh
    simp only [Scan.Fresh, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [NewEngine.mark, DisjointRead.read_field] using this
  list := by
    have := h.list
    simp only [SliceAt, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [NewEngine.mark, DisjointRead.read_field] using this
  empty := by
    have := h.empty
    simp only [SliceAt, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [NewEngine.mark, DisjointRead.read_field] using this
  mark := by simp [NewEngine.mark, readByte, storeLE]
  program k := by
    rw [← h.program k]
    fin_cases k <;> simp (disch := decide) only [NewEngine.mark, word, DisjointRead.read_field]

/-- The loop does not read the list of the spent outputs before Taproot. -/
theorem Fields.outputs {q size spare : Word}
    (h : Fields m r vm pair script len cap main alt hash g model) :
    Fields m r vm pair script len cap main alt hash g (withOutputs model vm q size spare) where
  zeros := by simpa (disch := decide) only [withOutputs, DisjointRead.read_field] using h.zeros
  flags := by simpa (disch := decide) only [withOutputs, DisjointRead.read_field] using h.flags
  index := by simpa (disch := decide) only [withOutputs, DisjointRead.read_field] using h.index
  tx k := by
    rw [← h.tx k]
    fin_cases k <;> simp (disch := decide) only [withOutputs, word, DisjointRead.read_field]
  caches := by simpa (disch := decide) only [withOutputs, DisjointRead.read_field] using h.caches
  fresh := by
    have := h.fresh
    simp only [Scan.Fresh, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [withOutputs, DisjointRead.read_field] using this
  list := by
    have := h.list
    simp only [SliceAt, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [withOutputs, DisjointRead.read_field] using this
  empty := by
    have := h.empty
    simp only [SliceAt, BitVec.add_assoc] at this ⊢
    simpa (disch := decide) only [withOutputs, DisjointRead.read_field] using this
  mark := by
    simpa (disch := decide) only [withOutputs, DisjointRead.read_field] using h.mark
  program k := by
    rw [← h.program k]
    fin_cases k <;> simp (disch := decide) only [withOutputs, word, DisjointRead.read_field]

/-- The words of a witness program. -/
def words (ver ptr n c : Word) (k : Fin 4) : Word :=
  if k = 0 then ver else if k = 1 then ptr else if k = 2 then n else c

/-- The engine for a native witness program, with every list of spent outputs. -/
theorem program_holdsWith {q size spare : Word} :
    Fields m r vm pair script 0 cap main alt false (words ver ptr n c)
      (programEngineWith m vm pair r main alt ver ptr n c q size spare) := by
  refine (finished_holds (len := 0) (model := programStacks vm pair 0 r main alt ver ptr n c)
    (fun off k fits _ apart => ?_) ?_ fun k => ?_).outputs
  · have away (o : Word) (lo : 384 ≤ o.toNat ∧ o.toNat + 8 ≤ 416) :
        DisjointRead (vm + o) 8 (vm + off) k := fun i hi => by
      rw [BitVec.add_assoc, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      have := vm.isLt
      omega
    rw [programStacks, BuildWitness.stored]
    iterate 4 rw [(away _ (by decide)).read_store]
  · simp (disch := decide) only [programStacks, BuildWitness.stored, DisjointRead.read_field]
    exact stacks_blank.1
  · fin_cases k <;>
      simp (disch := decide) only [programStacks, BuildWitness.stored, word, words,
        DisjointRead.read_field, Scan.read_eight, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat] <;> rfl

/-- The engine without such a list. -/
theorem program_holds :
    Fields m r vm pair script 0 cap main alt false (words ver ptr n c)
      (programEngine m vm pair r main alt ver ptr n c) :=
  program_holdsWith

/-- NewEngine has returned a new engine and a nil error. Between its four
allocations and its last instruction the runtime may answer more requests, as
`rest` says. -/
def Built (hash : Bool) (g : Fin 4 → Word) (rest : State → State → Prop) (p : Permissions)
    (live : Word → Prop) (respond : State → Option State) (sp vm pair main alt : Word)
    (r : Nat → Word) (m : Memory) (script len cap : Word) (t : State) : Prop :=
  ∃ mid before model, ViaStacks p live respond sp vm pair main alt r m mid ∧ rest mid before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
    SuccessWith model p live sp vm pair m r script len cap main alt t ∧
    Fields m r vm pair script len cap main alt hash g t.mem

end BtcLean.Impl.ISA.RV64.NewEngine
