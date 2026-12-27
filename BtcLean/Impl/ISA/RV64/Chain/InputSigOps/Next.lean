import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Hash
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Regs
import BtcLean.Impl.ISA.RV64.Chain.TokenWalk.Call

/-!
# The end test in the loop of Core's witness count for an input

The loop computes the end of the script again for each token, because the size and
the place of the bytes are in the script object.

Checked claims:

* `inputInline`, `inputBlock`: the end test for a script with its bytes inside
  the object and for a script with its bytes in a block.
* `vector_still`: a vector without a block stays one while its fields do not
  change.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {ptr b cell s stop : Word} {c n : Nat} {sig lock rest data : List UInt8}
  {witness : List (List UInt8)} {flags : Flags} {m heap : Memory}

/-- The next place in the loop: the end of the script or the next token. -/
def InputNext (cell stop : Word) (r : Nat → Word) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  t.pc = (if rest = [] then coreRV64CountWitnessSigOpsBase + 338#64
    else coreRV64CountWitnessSigOpsBase + 304#64) ∧
    t.regs 11 = stop ∧ InputLoop cell r t.regs ∧ t.mem = heap

set_option maxRecDepth 65536 in
/-- The end of a script with its bytes inside the object. -/
theorem inputInline (code : Linked p CoreConnectRV64.image heap)
    (regs : InputLoop cell r u) (u14 : u 14 = ptr) (u15 : u 15 = BitVec.ofNat 64 n)
    (short : n ≤ 28) (stop : r 10 + BitVec.ofNat 64 n = ptr + BitVec.ofNat 64 rest.length)
    (room : ptr.toNat + rest.length < 2 ^ 64) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 292#64, u, heap⟩
      (InputNext cell (r 10 + BitVec.ofNat 64 n) r rest heap) := by
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code' := code .countWitnessSigOps
  rv_run code' 304 338
  rw [up_down (by omega), stop]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ⟨?_, by rv_fact, ?_, rfl⟩
    · rw [ite_eq_left ((walk_empty room).mp yes)]
      rfl
    · constructor <;> (try dsimp only) <;> rv_fact
  · refine .done ⟨?_, by rv_fact, ?_, rfl⟩
    · rw [ite_eq_right fun empty => no ((walk_empty room).mpr empty)]
      rfl
    · constructor <;> (try dsimp only) <;> rv_fact

set_option maxRecDepth 65536 in
/-- The end of a script with its bytes in a block. -/
theorem inputBlock (code : Linked p CoreConnectRV64.image heap)
    (object : Shown p.readable 8 (r 10, 32))
    (regs : InputLoop cell r u) (u14 : u 14 = ptr) (u15 : u 15 = BitVec.ofNat 64 (n + 29))
    (small : n < 2 ^ 30) (block : readLE heap (r 10) 8 = s)
    (stop : s + BitVec.ofNat 64 n = ptr + BitVec.ofNat 64 rest.length)
    (room : ptr.toNat + rest.length < 2 ^ 64) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 326#64, u, heap⟩
      (InputNext cell (s + BitVec.ofNat 64 n) r rest heap) := by
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code' := code .countWitnessSigOps
  rv_run code' 304 338
  rw [size_word (by omega), stop]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ⟨?_, by rv_fact, ?_, rfl⟩
    · rw [ite_eq_right fun empty => Nat.not_le.mpr yes ((walk_empty room).mpr empty)]
      rfl
    · constructor <;> (try dsimp only) <;> rv_fact
  · refine .done ⟨?_, by rv_fact, ?_, rfl⟩
    · rw [ite_eq_left ((walk_empty room).mp (Nat.not_lt.mp no))]
      rfl
    · constructor <;> (try dsimp only) <;> rv_fact

/-- A vector without a block survives a step that keeps its fields. -/
theorem vector_still {a : Word} (h : ByteVector p H a [] 0#64 0 m) (copy : Copy m heap a a 24) :
    ByteVector p H a [] 0#64 0 heap := by
  have one := h.first
  have two := h.last
  have three := h.edge
  simp only [List.length_nil] at two three
  exact vector_empty (by rv_fact) (by rv_fact) (by rv_fact)

/-- The function is in the loop with the bytes `rest` in front of it. -/
def InputWalk (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (sig : List UInt8) (m : Memory) (stop : Word) (rest : List UInt8)
    (t : State) : Prop :=
  t.pc = (if rest = [] then coreRV64CountWitnessSigOpsBase + 338#64
    else coreRV64CountWitnessSigOpsBase + 304#64) ∧ t.regs 11 = stop ∧ InputLoop cell r t.regs ∧
    InputSaved p lib cell r t.mem ∧ ByteVector p H (r 2 - 184#64) [] 0#64 0 t.mem ∧
    ∃ data ptr b c, TokenWalk p H (r 2 - 4416#64, 4416) (r 2 - 192#64) (r 2 - 160#64) stop sig m
      rest data ptr b c t.mem

end BtcLean.Impl.ISA.RV64.Chain
