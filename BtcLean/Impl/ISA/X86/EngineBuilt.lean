import BtcLean.Impl.ISA.X86.EnginePushComplete
import BtcLean.Impl.ISA.X86.EngineWitnessAbsent

/-!
  # The fields of a new engine on x86-64

  NewEngine returns the same kind of engine for every output script. Only the
  P2SH mark differs. The script loop reads many fields of this engine before it
  writes them.

  Checked claims:
  * Each field that the loop reads first is zero, or it comes from the arguments
    of the constructor.
  * Both returns of the constructor give such an engine.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt assigned stackStores tokenFields tokenizer txCopy)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The bytes of a new engine. The mark is set for a P2SH input. -/
def built (hash : Bool) (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) : Memory :=
  bif hash then mark (completed m vm pair script len cap r main alt) vm
  else completed m vm pair script len cap r main alt

/-- NewEngine has returned a new engine and a nil error. -/
def Built (hash : Bool) (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs vm pair main alt : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (script len cap : Word) (t : State) : Prop :=
  ∃ before, ViaStacks p live respond sp fs vm pair main alt r f m before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    SuccessWith (built hash m vm pair script len cap r main alt)
      p live sp fs vm pair m r script len cap main alt t

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp fs vm pair script len cap main alt : Word} {s : State} {f : Flags}
  {hash : Bool}

/-- The return without P2SH. -/
theorem Returned.built (h : Returned p live respond sp fs vm pair main alt r f m script len cap s) :
    Built false p live respond sp fs vm pair main alt r f m script len cap s := h

/-- The return for a P2SH input. -/
theorem ReturnedHash.built
    (h : ReturnedHash p live respond sp fs vm pair main alt r f m script len cap s) :
    Built true p live respond sp fs vm pair main alt r f m script len cap s := by
  obtain ⟨before, via, ret, last, ok, -⟩ := h
  exact ⟨before, via, ret, last, ok⟩

namespace Built

/-- The memory after the return. -/
theorem data (h : Built hash p live respond sp fs vm pair main alt r f m script len cap s) :
    FrameData p live sp vm pair m r script len cap
      (NewEngine.built hash m vm pair script len cap r main alt) s.mem := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, data⟩ := h
  exact data

/-- The stack pointer after the return. -/
theorem top (h : Built hash p live respond sp fs vm pair main alt r f m script len cap s) :
    s.regs 4 = r 4 + 8 := by
  obtain ⟨-, -, -, -, -, eq, -⟩ := h
  exact eq

/-- A field without the P2SH mark. -/
private theorem plain
    (h : Built hash p live respond sp fs vm pair main alt r f m script len cap s) (off : Word)
    (n : Nat) (fits : off.toNat + n ≤ 440) (apart : off.toNat + n ≤ 82 ∨ 83 ≤ off.toNat) :
    readLE s.mem (vm + off) n =
      readLE (completed m vm pair script len cap r main alt) (vm + off) n := by
  rw [h.data.bytes.read off n fits]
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
theorem zeros (h : Built hash p live respond sp fs vm pair main alt r f m script len cap s) :
    readLE s.mem (vm + 80) 2 = 0 ∧ readLE s.mem (vm + 168) 8 = 0 ∧
    readLE s.mem (vm + 312) 1 = 0 ∧ readLE s.mem (vm + 344) 1 = 0 ∧
    readLE s.mem (vm + 352) 8 = 0 ∧ readLE s.mem (vm + 360) 8 = 0 ∧
    readLE s.mem (vm + 368) 8 = 0 ∧ readLE s.mem (vm + 376) 8 = 0 ∧
    readLE s.mem (vm + 392) 8 = 0 ∧ readLE s.mem (vm + 424) 8 = 0 ∧
    readLE s.mem (vm + 432) 8 = 0 := by
  simp (disch := decide) only [h.plain, completed, txCopy, List.foldl_cons,
    List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores,
    scriptsModel, BitVec.reduceAdd, DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
  all_goals simp [readLE]

/-- The arguments of the constructor. -/
theorem arguments (h : Built hash p live respond sp fs vm pair main alt r f m script len cap s) :
    readLE s.mem vm 4 = ((r 8).truncate 32).zeroExtend 64 ∧ readLE s.mem (vm + 72) 8 = r 6 ∧
    readLE s.mem (vm + 88) 8 = r 9 ∧
    ∀ k : Fin 8, readLE s.mem (vm + word (8 + 8 * k.val)) 8 =
      readLE m (r 7 + BitVec.ofNat 64 (8 * k.val)) 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have zero : vm + 0 = vm := BitVec.add_zero vm
    have flags := h.plain 0 4 (by decide) (.inl (by decide))
    rw [zero] at flags
    rw [flags]
    have eq : readLE (completed m vm pair script len cap r main alt) (vm + 0) 4 =
        readLE (stacksModel vm pair len r main alt) (vm + 0) 4 := by
      simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil, tokenModel,
        tokenizer, tokenFields, DisjointRead.read_field]
    rw [zero] at eq
    exact eq.trans (stacksModel_flags vm pair len r main alt)
  · rw [h.plain 72 8 (by decide) (.inl (by decide))]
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

/-- The tokenizer is at the start of the first script that is not empty. -/
theorem fresh (h : Built hash p live respond sp fs vm pair main alt r f m script len cap s) :
    Scan.Fresh s.mem (vm + 176) (if len = 0 then r 0 else script)
      (if len = 0 then r 3 else len) (if len = 0 then r 1 else cap) := by
  simp (disch := decide) only [Scan.Fresh, BitVec.add_assoc, BitVec.reduceAdd, h.plain]
  simpa only [Scan.Fresh, BitVec.add_assoc, BitVec.reduceAdd] using
    completed_fresh m vm pair script len cap r main alt

/-- The list of scripts, the index of the first script that is not empty, and
the two empty stacks. -/
theorem headers (h : Built hash p live respond sp fs vm pair main alt r f m script len cap s) :
    SliceAt s.mem (vm + 128) pair 2 2 ∧
    readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
    SliceAt s.mem (vm + 288) main 0 1003 ∧ SliceAt s.mem (vm + 320) alt 0 1000 := by
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, h.plain, completed, BitVec.reduceAdd,
    txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields,
    DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] using
    stacksModel_headers vm pair len r main alt

/-- The P2SH mark. -/
theorem marker (h : Built hash p live respond sp fs vm pair main alt r f m script len cap s) :
    readLE s.mem (vm + 82) 1 = bif hash then 1 else 0 := by
  rw [h.data.bytes.read 82 1 (by decide)]
  cases hash
  · simp (disch := decide) only [NewEngine.built, Bool.cond_false, completed, txCopy, List.foldl_cons,
      List.foldl_nil, tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
    exact stacksModel_marker vm pair len r main alt
  simp [NewEngine.built, mark, readByte, storeLE]

end Built

end BtcLean.Impl.ISA.X86.NewEngine
