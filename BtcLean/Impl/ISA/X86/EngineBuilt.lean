import BtcLean.Impl.ISA.X86.CanonicalPushRuntime
import BtcLean.Impl.ISA.X86.EngineProgramModel
import BtcLean.Impl.ISA.X86.EnginePushComplete
import BtcLean.Impl.ISA.X86.EngineWitnessAbsent

/-!
  # The fields of a new engine on x86-64

  NewEngine returns the same kind of engine for every output script. Only the
  P2SH mark and the words of a witness program differ. The script loop reads many
  fields of this engine before it writes them.

  Checked claims:
  * Each field that the loop reads first is zero, or it comes from the arguments
    of the constructor.
  * The engine holds the words of its witness program.
  * Both returns of the constructor without a witness program give such an engine.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt assigned stackStores tokenFields tokenizer txCopy)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The bytes of a new engine without a witness program. The mark is set for a P2SH
input. -/
def closed (hash : Bool) (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) : Memory :=
  bif hash then mark (completed m vm pair script len cap r main alt) vm
  else completed m vm pair script len cap r main alt

/-- The bytes of a new engine. The words of the witness program are `g`, and `o`
is the table of the spent outputs with its length. -/
def built (hash : Bool) (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) (g : Option ProgramWords) (o : Word × Word := (0, 0)) : Memory :=
  holding g (closed hash m vm pair script len cap r main alt) vm o

/-- The state after the return of NewEngine, with a new engine and a nil error. -/
def BuiltWith (hash : Bool) (p : Permissions) (live : Word → Prop) (sp fs vm pair main alt : Word)
    (r : Nat → Word) (m : Memory) (script len cap : Word) (t : State)
    (g : Option ProgramWords := none) (o : Word × Word := (0, 0)) : Prop :=
  SuccessWith (built hash m vm pair script len cap r main alt g o)
    p live sp fs vm pair m r script len cap main alt t

/-- What NewEngine does between its four allocations and its last instruction. For a
witness program inside P2SH the runtime answers the three requests of
canonicalDataPushScript, and otherwise none. -/
def Rest (p : Permissions) (respond : State → Option State) (s t : State) : Prop :=
  s = t ∨ ∃ b g fs src n, n ≤ 75 ∧ CanonicalPush.Via p respond b g fs src n s t

/-- NewEngine has returned a new engine and a nil error. It did not ask a fetcher. -/
def Built (hash : Bool) (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs vm pair main alt : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (script len cap : Word) (t : State) (g : Option ProgramWords := none)
    (o : Word × Word := (0, 0)) : Prop :=
  ∃ mid before, ViaStacks p live respond sp fs vm pair main alt r f m mid ∧
    Rest p respond mid before ∧ firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before t ∧
    BuiltWith hash p live sp fs vm pair main alt r m script len cap t g o

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp fs vm pair script len cap main alt : Word} {s : State} {f : Flags}
  {hash : Bool} {g : Option ProgramWords} {o : Word × Word}

/-- The return without P2SH. -/
theorem Returned.built (h : Returned p live respond sp fs vm pair main alt r f m script len cap s) :
    Built false p live respond sp fs vm pair main alt r f m script len cap s := by
  obtain ⟨before, via, rest⟩ := h
  exact ⟨before, before, via, .inl rfl, rest⟩

/-- The return for a P2SH input. -/
theorem ReturnedHash.built
    (h : ReturnedHash p live respond sp fs vm pair main alt r f m script len cap s) :
    Built true p live respond sp fs vm pair main alt r f m script len cap s := by
  obtain ⟨before, via, ret, last, ok, -⟩ := h
  exact ⟨before, before, via, .inl rfl, ret, last, ok⟩

/-- The state after the return. -/
theorem Built.done
    (h : Built hash p live respond sp fs vm pair main alt r f m script len cap s g o) :
    BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o := by
  obtain ⟨-, -, -, -, -, -, ok⟩ := h
  exact ok

namespace BuiltWith

/-- The memory after the return. -/
theorem data (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o) :
    FrameData p live sp vm pair m r script len cap
      (NewEngine.built hash m vm pair script len cap r main alt g o) s.mem := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, data⟩ := h
  exact data

/-- The stack pointer after the return. -/
theorem top (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o) :
    s.regs 4 = r 4 + 8 := by
  exact h.2.1

/-- A field without the P2SH mark and the words that belong to a witness program. -/
private theorem plain
    (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o) (off : Word)
    (n : Nat) (fits : off.toNat + n ≤ 440) (apart : off.toNat + n ≤ 82 ∨ 83 ≤ off.toNat)
    (other : off.toNat + n ≤ 384 ∨ 416 ≤ off.toNat)
    (outputs : off.toNat + n ≤ 104 ∨ 128 ≤ off.toNat) :
    readLE s.mem (vm + off) n =
      readLE (completed m vm pair script len cap r main alt) (vm + off) n := by
  rw [h.data.bytes.read off n fits, NewEngine.built, read_holding other outputs fits]
  cases hash
  · rfl
  change readLE (mark _ vm) _ _ = _
  rw [mark, DisjointRead.read_field]
  intro i
  have := i.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  change 1 ≤ (2 ^ 64 - 82 + _) % _
  omega

/-- The zero fields. -/
theorem zeros (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o) :
    readLE s.mem (vm + 80) 2 = 0 ∧ readLE s.mem (vm + 168) 8 = 0 ∧
    readLE s.mem (vm + 312) 1 = 0 ∧ readLE s.mem (vm + 344) 1 = 0 ∧
    readLE s.mem (vm + 352) 8 = 0 ∧ readLE s.mem (vm + 360) 8 = 0 ∧
    readLE s.mem (vm + 368) 8 = 0 ∧ readLE s.mem (vm + 376) 8 = 0 ∧
    readLE s.mem (vm + 424) 8 = 0 ∧ readLE s.mem (vm + 432) 8 = 0 := by
  simp (disch := decide) only [h.plain, completed, txCopy, List.foldl_cons,
    List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores,
    scriptsModel, BitVec.reduceAdd, DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
  all_goals simp [readLE]

/-- The arguments of the constructor. -/
theorem arguments
    (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o) :
    readLE s.mem vm 4 = ((r 8).truncate 32).zeroExtend 64 ∧ readLE s.mem (vm + 72) 8 = r 6 ∧
    readLE s.mem (vm + 88) 8 = r 9 ∧
    ∀ k : Fin 8, readLE s.mem (vm + word (8 + 8 * k.val)) 8 =
      readLE m (r 7 + BitVec.ofNat 64 (8 * k.val)) 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have zero : vm + 0 = vm := BitVec.add_zero vm
    have flags := h.plain 0 4 (by decide) (.inl (by decide)) (.inl (by decide)) (.inl (by decide))
    rw [zero] at flags
    rw [flags]
    have eq : readLE (completed m vm pair script len cap r main alt) (vm + 0) 4 =
        readLE (stacksModel vm pair len r main alt) (vm + 0) 4 := by
      simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil, tokenModel,
        tokenizer, tokenFields, DisjointRead.read_field]
    rw [zero] at eq
    exact eq.trans (stacksModel_flags vm pair len r main alt)
  · rw [h.plain 72 8 (by decide) (.inl (by decide)) (.inl (by decide)) (.inl (by decide))]
    exact (completed_input m vm pair script len cap r main alt).1
  · simp (disch := decide) only [h.plain, completed, txCopy, List.foldl_cons,
      List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores,
      scriptsModel, BitVec.reduceAdd, DisjointRead.read_field]
    unfold assigned
    split <;> simp (disch := decide) only [fields, DisjointRead.read_field, Scan.read_eight]
  · intro k
    fin_cases k <;>
    · simp (disch := decide) only [word, h.plain, completed, txCopy, List.foldl_cons,
        List.foldl_nil, DisjointRead.read_field, Scan.read_eight, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]

/-- The pointer to the cached hashes of the transaction, and the amount of the
spent output. -/
theorem cached (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o) :
    readLE s.mem (vm + 96) 8 = r 10 ∧ readLE s.mem (vm + 416) 8 = r 11 := by
  simp (disch := decide) only [h.plain, completed, txCopy, List.foldl_cons,
    List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores,
    scriptsModel, BitVec.reduceAdd, DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field, Scan.read_eight, and_self]

/-- The tokenizer is at the start of the first script that is not empty. -/
theorem fresh (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o) :
    Scan.Fresh s.mem (vm + 176) (if len = 0 then r 0 else script)
      (if len = 0 then r 3 else len) (if len = 0 then r 1 else cap) := by
  simp (disch := decide) only [Scan.Fresh, BitVec.add_assoc, BitVec.reduceAdd, h.plain]
  simpa only [Scan.Fresh, BitVec.add_assoc, BitVec.reduceAdd] using
    completed_fresh m vm pair script len cap r main alt

/-- The list of scripts, the index of the first script that is not empty, and
the two empty stacks. -/
theorem headers (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o) :
    SliceAt s.mem (vm + 128) pair 2 2 ∧
    readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
    SliceAt s.mem (vm + 288) main 0 1003 ∧ SliceAt s.mem (vm + 320) alt 0 1000 := by
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, h.plain, completed, BitVec.reduceAdd,
    txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields,
    DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] using
    stacksModel_headers vm pair len r main alt

/-- The P2SH mark. -/
theorem marker (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o) :
    readLE s.mem (vm + 82) 1 = bif hash then 1 else 0 := by
  rw [h.data.bytes.read 82 1 (by decide), NewEngine.built,
    read_holding (.inl (by decide)) (.inl (by decide)) (by decide)]
  cases hash
  · simp (disch := decide) only [closed, Bool.cond_false, completed, txCopy,
      List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
    exact stacksModel_marker vm pair len r main alt
  simp [closed, mark, readByte, storeLE]

/-- The pointer of the witness program is zero if there is none. -/
theorem pointer (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s g o) :
    readLE s.mem (vm + 392) 8 = g.elim 0 ProgramWords.ptr := by
  rw [h.data.bytes.read 392 8 (by decide), NewEngine.built]
  cases g with
  | some g => exact (holding_words g _ vm o).2.1
  | none =>
    cases hash
    · exact completed_noWitness m vm pair script len cap r main alt
    · simp (disch := decide) only [holding, Option.elim_none, closed, Bool.cond_true, mark,
        DisjointRead.read_field, completed_noWitness]

/-- The words of the witness program. -/
theorem words {g : ProgramWords}
    (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s (some g) o) :
    readLE s.mem (vm + 384) 8 = g.ver ∧ readLE s.mem (vm + 392) 8 = g.ptr ∧
    readLE s.mem (vm + 400) 8 = g.len ∧ readLE s.mem (vm + 408) 8 = g.cap := by
  have words := holding_words g (closed hash m vm pair script len cap r main alt) vm o
  simp (disch := decide) only [h.data.bytes.read, NewEngine.built, words, and_self]

/-- The table of the spent outputs. -/
theorem outputs {g : ProgramWords}
    (h : BuiltWith hash p live sp fs vm pair main alt r m script len cap s (some g) o) :
    readLE s.mem (vm + 104) 8 = o.1 ∧ readLE s.mem (vm + 112) 8 = o.2 ∧
    readLE s.mem (vm + 120) 8 = o.2 := by
  have words := holding_outputs g (closed hash m vm pair script len cap r main alt) vm o
  simp (disch := decide) only [h.data.bytes.read, NewEngine.built, words, and_self]

end BuiltWith

end BtcLean.Impl.ISA.X86.NewEngine
