import BtcLean.Impl.ISA.RV64.EngineWitnessClonePublish
import BtcLean.Impl.ISA.RV64.ExecuteCloneByte

/-!
  # Writes into a newly allocated transaction array

  Checked claims:
  * Words and records lie above every originally readable byte.
  * Each copy and pointer store leaves the original frame, transaction
    and code images unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {dst src : Word} {n k : Nat}

/-- A row or pointer slot occupies fresh aligned, nonwrapping storage. -/
def CloneSpan (dst : Word) (n : Nat) : Prop :=
  0x4070000 ≤ dst.toNat ∧ dst.toNat + n ≤ 2 ^ 64 ∧ dst.toNat % 8 = 0

/-- Each word-aligned field of the allocation is fresh and aligned as well. -/
theorem CloneSpan.field (span : CloneSpan dst n) {off : Nat}
    (fits : off + k ≤ n) (pos : 0 < k) (aligned : off % 8 = 0) :
    CloneSpan (dst + word off) k := by
  unfold CloneSpan at *
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : dst.toNat + off < 2 ^ 64)]
  omega

/-- Every earlier readable range is disjoint from a fresh slot or row. -/
theorem CloneSpan.avoid (span : CloneSpan dst n)
    (old : Span permissions.readable src k) : DisjointRead dst n src k := by
  intro j hj
  have lo := span.1
  have fit := span.2.1
  have below : (src + word j).toNat < 0x4070000 := old.2 _ hj
  rw [BitVec.toNat_sub]
  unfold word at below
  omega

/-- Writes to the new arrays cannot change the earlier executable bytes. -/
theorem CloneSpan.textGap (span : CloneSpan dst n) :
    DisjointRead dst n btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size :=
  span.avoid (readable (by decide +kernel))

/-- The previous frame, including its saved signing link, survives each write. -/
theorem CloneSpan.kept (span : CloneSpan dst n) (change : Framed m heap dst n) :
    CloneFrame m heap :=
  ⟨fun _ _ held _ => change _ _ (span.avoid held),
    change _ _ (span.avoid (readable (by decide)))⟩

/-- All eight local header fields survive in the same order. -/
theorem CloneSpan.localFields (span : CloneSpan dst n) (change : Framed m heap dst n)
    (prior : CloneLocal body m) : CloneLocal body heap := by
  apply prior.after
  intro off len _ hi
  apply change _ _ (span.avoid (readable ?_))
  rw [BitVec.toNat_add]
  have : cloneSP.toNat + 200 ≤ 0x4070000 := by decide
  omega

/-- The write barrier is still disabled after any such framed writes. -/
theorem CloneFrame.disabled (entry : CloneAt body i method ptr code t c)
    (frame : CloneFrame c.mem heap) : readLE heap btcdRV64Barrier 4 = 0 :=
  (frame.1 _ _ (readable (by decide))
    (separate (by decide) (by decide) (by decide))).trans entry.disabled

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
