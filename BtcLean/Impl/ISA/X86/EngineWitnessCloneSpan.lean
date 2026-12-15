import BtcLean.Impl.ISA.X86.EngineWitnessCloneInput

/-!
  # The copy destinations and prior memory

  Checked claims:
  * New rows and table entries have canonical user addresses.
  * Their writes preserve the original data, stack and local message.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {dst src : Word} {k : Nat}

/-- A transaction copy span lies above the original readable objects
and ends within canonical user memory. -/
def CloneSpan (dst : Word) (n : Nat) : Prop :=
  0x4070000 ≤ dst.toNat ∧ dst.toNat + n ≤ 2 ^ 47

/-- Any positive-width field within the allocation is also in the high region. -/
theorem CloneSpan.field (span : CloneSpan dst n) {off : Nat}
    (fits : off + k ≤ n) (pos : 0 < k) : CloneSpan (dst + word off) k := by
  unfold CloneSpan at *
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Earlier accessible objects are disjoint from each new write. -/
theorem CloneSpan.avoid (span : CloneSpan dst n)
    (old : Span permissions.readable src k) : DisjointRead dst n src k := by
  intro j hj
  have below : (src + word j).toNat < 0x4070000 := old.2 _ hj
  rw [BitVec.toNat_sub]
  unfold word at below
  unfold CloneSpan at span
  omega

/-- An isolated write to a new array preserves the caller's protected memory. -/
theorem CloneSpan.kept (span : CloneSpan dst n) (change : Framed m heap dst n) :
    CloneFrame m heap :=
  fun _ _ held _ => change _ _ (span.avoid held)

/-- All eight fields of the lower transaction header also survive. -/
theorem CloneSpan.localFields (span : CloneSpan dst n) (change : Framed m heap dst n)
    (prior : CloneLocal body m) : CloneLocal body heap := by
  apply prior.after
  intro off len _ hi
  apply change _ _ (span.avoid ?_)
  refine (readable ?_).mono (fun _ h => h.2)
  rw [BitVec.toNat_add]
  have : cloneSP.toNat + 200 ≤ 0x4070000 := by decide
  omega

/-- The original write barrier test remains false across all framed work. -/
theorem CloneRequest.disabled (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (frame : CloneFrame b.mem heap) :
    readLE heap btcdAMD64Barrier 4 = 0 :=
  (start.original frame (by decide) (by decide)).trans entry.disabled

/-- Original user reads remain legal after permission growth. -/
theorem cloneRead {x : Word} (prior : permissions.Within p)
    (hi : x.toNat + n ≤ 0x4070000) : UserSpan p.readable x n :=
  (readable hi).mono (fun a h => ⟨h.1, prior.2.1 a h.2⟩)

/-- A bounded cursor comparison agrees for signed and unsigned indices. -/
theorem cloneBounds (limit : k ≤ 2 ^ 17) (lt : n < k) :
    (word n).toInt < (word k).toInt ∧ (word n).toNat < (word k).toNat := by
  simp only [word, BitVec.toInt, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
