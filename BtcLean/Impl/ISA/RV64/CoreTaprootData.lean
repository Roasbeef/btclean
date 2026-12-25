import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Script.Sighash.Taproot
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The execution data of a tapscript on RV64

  VerifyWitnessProgram keeps its execution data at offset 552 of its frame.
  Before the run of a tapscript the leaf hash and the annex are set. The
  tapscript itself also sees the budget, and later the call may set the code
  separator and the hash of the signed output.

  Checked claims:
  * The fields survive every change that misses the first 74 bytes, and every
    allocator call that keeps them.
  * `TapReady` states a contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Script (tapscriptLeafVersion)
open BtcLean.Script.Sighash.Taproot (shaAnnex)
open BtcLean.Script.Taproot (tapLeafHash)
open ShaReply (argument)
open Tokenizer (word)

/-- The execution data at `sp + 552` has the hash of the leaf `script` and
the annex. -/
structure TapData (m : Memory) (sp : Word) (annex : Option (List UInt8)) (script : List UInt8) :
    Prop where
  /-- The leaf hash is set. -/
  marked : readLE m (sp + 552#64) 1 = 1
  /-- The leaf hash. -/
  hash : argument m (sp + 553#64) 32#64 = tapLeafHash tapscriptLeafVersion script
  /-- The annex fields are set. -/
  checked : readLE m (sp + 592#64) 1 = 1
  /-- The mark of the annex. -/
  present : readLE m (sp + 593#64) 1 = if annex.isSome then 1 else 0
  /-- The hash of the annex. -/
  digest : ∀ a, annex = some a → argument m (sp + 594#64) 32#64 = shaAnnex a

/-- The state at the call of ExecuteWitnessScript, as the run of the tapscript
sees it: the execution data with the budget `weight + 50`, no code separator
and no hash of the signed output yet. The budget is small. -/
def TapReady (m : Memory) (sp : Word) (annex : Option (List UInt8)) (script : List UInt8)
    (weight : Nat) : Prop :=
  TapData m sp annex script ∧ readLE m (sp + 585#64) 1 = 0 ∧ readLE m (sp + 626#64) 1 = 1 ∧
    readLE m (sp + 632#64) 8 = word weight + 50#64 ∧ readLE m (sp + 672#64) 1 = 0 ∧
    weight < 2 ^ 32

variable {ok : Word → Prop} {H : Heap ok} {m heap : Memory} {sp : Word}
  {annex : Option (List UInt8)} {script : List UInt8} {rs : List (Word × Nat)}

/-- The fields survive changes elsewhere. -/
theorem TapData.keep (h : TapData m sp annex script) (keep : Changes rs m heap)
    (gap : Clear rs (sp + 552#64) 74) : TapData heap sp annex script := by
  have at_ (o w : Nat) (fit : o + w ≤ 74) : Clear rs (sp + (552#64 + BitVec.ofNat 64 o)) w := by
    rw [← BitVec.add_assoc]
    exact gap.field o w fit
  refine ⟨(keep.read (by simpa using at_ 0 1 (by decide))).trans h.marked, ?_,
    (keep.read (at_ 40 1 (by decide))).trans h.checked,
    (keep.read (at_ 41 1 (by decide))).trans h.present, fun a is => ?_⟩
  · exact (keep.argument (at_ 1 32 (by decide))).trans h.hash
  · exact (keep.argument (at_ 42 32 (by decide))).trans (h.digest a is)

/-- The fields survive a step that keeps the bytes the program owns. -/
theorem TapData.held (h : TapData m sp annex script) (keep : H.Keeps rs m heap)
    (own : H.Owned m (sp + 552#64) 74) (gap : Clear rs (sp + 552#64) 74) :
    TapData heap sp annex script := by
  have at_ (o w : Nat) (fit : o + w ≤ 74) : Clear rs (sp + (552#64 + BitVec.ofNat 64 o)) w ∧
      H.Owned m (sp + (552#64 + BitVec.ofNat 64 o)) w := by
    rw [← BitVec.add_assoc]
    exact ⟨gap.field o w fit, own.field o w fit⟩
  have one (o : Nat) (fit : o + 1 ≤ 74) :
      readLE heap (sp + (552#64 + BitVec.ofNat 64 o)) 1 =
        readLE m (sp + (552#64 + BitVec.ofNat 64 o)) 1 :=
    keep.read (at_ o 1 fit).2 (at_ o 1 fit).1
  have two (o : Nat) (fit : o + 32 ≤ 74) :
      argument heap (sp + (552#64 + BitVec.ofNat 64 o)) 32#64 =
        argument m (sp + (552#64 + BitVec.ofNat 64 o)) 32#64 :=
    keep.argument (at_ o 32 fit).2 (at_ o 32 fit).1
  refine ⟨(one 0 (by decide)).trans h.marked, (two 1 (by decide)).trans h.hash,
    (one 40 (by decide)).trans h.checked, (one 41 (by decide)).trans h.present, fun a is =>
      (two 42 (by decide)).trans (h.digest a is)⟩

end BtcLean.Impl.ISA.RV64.CoreTaproot
