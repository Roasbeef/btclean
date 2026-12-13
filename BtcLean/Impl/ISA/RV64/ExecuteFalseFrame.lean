import BtcLean.Impl.ISA.RV64.ExecuteFalse

/-!
  # The three RV64 return links for ErrEvalFalse

  The earlier Step stack holds the condition frame and both nested
  pop frames. Only the condition, loop and wrapper links are needed
  after conversion. The runtime may use the condition's spill slots.

  Checked claims:
  * The three links are present at the conversion request.
  * The main stack depth is zero and the live inputs are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State}

/-- The memory at the second conversion. The base is the old
Step stack pointer. -/
def rejectMemory (m : Memory) (sp vm : Word) : Memory :=
  falseStores (falseMemory m sp vm) (sp + 208)

/-- The depth write and the three method frames are the only
possible differences at the error conversion. -/
theorem rejectMemory_read {a : Word} {n : Nat}
    (stack : DisjointRead sp 296 a n) (depth : DisjointRead (vm + 296) 8 a n)
    (m : Memory) :
    readLE (rejectMemory m sp vm) a n = readLE m a n := by
  have sep : DisjointRead (vm + 288 + 8) 8 a n := by rw [BitVec.add_assoc]; exact depth
  exact (falseStores_framed _ _ _ _ (stack.storeField 208 48 (by decide))).trans
    ((popped_read (stack.storeField 48 160 (by decide)) sep _ _).trans
      (beforePop_framed _ _ _ _ stack))

/-- The three caller links needed for the nested returns. -/
def ErrorLinks (m : Memory) (sp ra : Word) : Prop :=
  readLE m (sp + 208) 8 = btcdRV64ExecuteLoopBase + 60 ∧
  readLE m (sp + 256) 8 = btcdRV64ExecuteBase + 60 ∧ readLE m (sp + 280) 8 = ra

/-- The saved link for the condition and both older links survive
all three prologues, the depth store and error construction. -/
theorem rejectMemory_links (calls : SavedCalls m sp vm ra)
    (clear : DisjointRead sp 296 vm 440) : ErrorLinks (rejectMemory m sp vm) sp ra := by
  have depth := clear.flip.storeField 296 8 (by decide)
  have keep (off : Word) (used : off = 208 ∨ off = 256 ∨ off = 280) :
      readLE (falseMemory m sp vm) (sp + off) 8 = readLE (beforePop m sp) (sp + off) 8 := by
    apply popped_read
    · apply DisjointRead.atOffsets
      rcases used with rfl | rfl | rfl <;> decide
    rw [BitVec.add_assoc]
    rcases used with rfl | rfl | rfl
    · exact depth.field 208 8 (by decide)
    · exact depth.field 256 8 (by decide)
    exact depth.field 280 8 (by decide)
  have upper (off : Word) (used : off = 256 ∨ off = 280) :
      readLE (rejectMemory m sp vm) (sp + off) 8 = readLE m (sp + off) 8 := by
    have safe : DisjointRead (sp + 208) 48 (sp + off) 8 := by
      apply DisjointRead.atOffsets
      rcases used with rfl | rfl <;> decide
    exact (falseStores_framed _ _ _ _ safe).trans ((keep off (.inr used)).trans
      ((safe.storeField 0 8 (by decide)).read_store _ _))
  refine ⟨?_, (upper _ (.inl rfl)).trans calls.2.1, (upper _ (.inr rfl)).trans calls.2.2.2.1⟩
  rw [rejectMemory, (falseStores_fields _ _).1, keep _ (.inl rfl)]
  simp [beforePop, Scan.read_eight]

/-- At the final conversion the top item has been removed and
the engine's main stack depth is zero. -/
theorem rejectMemory_depth (m : Memory) (clear : DisjointRead sp 296 vm 440) :
    readLE (rejectMemory m sp vm) (vm + 296) 8 = 0 := by
  have safe := (clear.storeField 208 48 (by decide)).field 296 8 (by decide)
  unfold rejectMemory
  erw [falseStores_framed _ _ _ _ safe]
  simp only [falseMemory, popped, nipped, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, Scan.read_eight]

/-- The live inputs at the final condition call survive the pops
and three stores in the false branch. -/
theorem rejectMemory_kept (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (free : StackClear live old) :
    Preserved live old 296 m (rejectMemory heap (base old) vm) := by
  intro a n alive outside
  have stack := (separate (free a n alive outside)).1
  exact (rejectMemory_read stack ((engine.apart alive).storeField 296 8 (by decide)) _).trans
    (keep a n alive outside)

end BtcLean.Impl.ISA.RV64.Execute
