import BtcLean.Impl.ISA.X86.ExecuteCheckFields
import BtcLean.Impl.ISA.X86.ExecuteInvoke

/-!
  # A signature check reads the arguments of NewEngine on x86-64

  Checked claims:
  * The constructor stores its arguments in the engine.
  * They are still there at any point where the fixed fields are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt assigned stackStores tokenFields tokenizer txCopy)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old fs vm pair script main alt : Word} {s : State} {live : Word → Prop} {len sigCap : Word}

private theorem copied (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) :
    let model := completed m vm pair script len cap r main alt
    (∀ k : Fin 8, readLE model (vm + 8 + BitVec.ofNat 64 (8 * k.val)) 8 =
      readLE m (r 7 + BitVec.ofNat 64 (8 * k.val)) 8) ∧
    readLE model (vm + 72) 8 = r 6 := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;>
      simp (disch := decide) [completed, txCopy, BitVec.add_assoc, DisjointRead.read_field,
        Scan.read_eight]
  · simp (disch := decide) only [completed, Scan.read_eight]

private theorem stored (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) :
    let model := completed m vm pair script len cap r main alt
    readLE model (vm + 0) 4 = ((r 8).truncate 32).zeroExtend 64 ∧
    readLE model (vm + 88) 8 = r 9 ∧
    readLE model (vm + 128) 8 = pair ∧ readLE model (vm + 136) 8 = 2 := by
  constructor
  · simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
      tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
    simpa using stacksModel_flags vm pair len r main alt
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel,
    DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field, Scan.read_eight] <;> simp

/-- The engine holds the arguments of NewEngine at any point where its fixed
fields are unchanged and the second script is active. -/
theorem Locked.opened (locked : Locked vm pair s.mem heap)
    (success : Success p live old fs vm pair m r script len sigCap main alt s)
    (active : PushContext heap vm 1) : CheckFields vm pair r m heap := by
  have data := returnedFrame success
  have engine (off : Nat) (n : Nat) (fits : off + n ≤ 440)
      (apart : ∀ w ∈ ([(152, 8), (160, 8), (168, 8), (176, 88), (296, 8), (376, 8)] :
        List (Nat × Nat)), off + n ≤ w.1 ∨ w.1 + w.2 ≤ off) :
      readLE heap (vm + word off) n =
        readLE (completed m vm pair script len sigCap r main alt) (vm + word off) n := by
    have gap (w : Nat × Nat) (mem : w ∈ ([(152, 8), (160, 8), (168, 8), (176, 88), (296, 8),
        (376, 8)] : List (Nat × Nat))) :
        DisjointRead (vm + word w.1) w.2 (vm + word off) n := by
      have sep := apart w mem
      have low : w.1 + w.2 ≤ 440 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine DisjointRead.atOffsets vm fun j => ?_
      have := j.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_add, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
    refine (locked.1 _ _ ⟨.inl ⟨off, fits, rfl⟩, gap (152, 8) (by simp), gap (160, 8) (by simp),
      gap (168, 8) (by simp), gap (176, 88) (by simp), gap (296, 8) (by simp),
      gap (376, 8) (by simp)⟩).trans ?_
    refine data.bytes.read (word off) n ?_
    rw [word, BitVec.toNat_ofNat]
    omega
  have header (off : Nat) (fits : off + 8 ≤ 48) :
      readLE heap (pair + word off) 8 = readLE s.mem (pair + word off) 8 := by
    have whole := (data.array.apart data.engine.protectedSpan).flip
    have gap (w n : Nat) (low : w + n ≤ 440) :
        DisjointRead (vm + word w) n (pair + word off) 8 :=
      (whole.storeField w n low).field off 8 fits
    exact locked.1 _ _ ⟨.inr ⟨off, fits, rfl⟩, gap 152 8 (by decide), gap 160 8 (by decide),
      gap 168 8 (by decide), gap 176 88 (by decide), gap 296 8 (by decide),
      gap 376 8 (by decide)⟩
  have model := stored m vm pair script len sigCap r main alt
  have source := copied m vm pair script len sigCap r main alt
  have zero : vm + word 0 = vm := BitVec.add_zero vm
  have flags := (engine 0 4 (by decide) (by decide)).trans model.1
  rw [zero] at flags
  refine ⟨flags, fun k => ?_, (engine 72 8 (by decide) (by decide)).trans source.2,
    (engine 88 8 (by decide) (by decide)).trans model.2.1,
    ⟨(engine 128 8 (by decide) (by decide)).trans model.2.2.1,
      (engine 136 8 (by decide) (by decide)).trans model.2.2.2⟩, ⟨active.1, locked.2⟩,
    ⟨(engine 392 8 (by decide) (by decide)).trans (completed_noWitness ..),
      active.2.2.2.2.1⟩, ?_⟩
  · refine Eq.trans ?_ (source.1 k)
    fin_cases k <;> simpa [word, BitVec.add_assoc] using engine _ 8 (by decide) (by decide)
  · have locking := data.locking
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] at locking ⊢
    exact ⟨(header 24 (by decide)).trans locking.1, (header 32 (by decide)).trans locking.2.1,
      (header 40 (by decide)).trans locking.2.2⟩

end BtcLean.Impl.ISA.X86.Execute
