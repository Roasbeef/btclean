import BtcLean.Impl.ISA.RV64.ExecutePatternStart
import BtcLean.Impl.ISA.Spend.SignatureCapacity

/-!
  # The RV64 allocation request for a canonical signature push

  Checked claims:
  * Each branch reserves exactly the header plus the signature.
  * The linked allocator trampoline receives a byte type, zero
    initial length, the exact capacity and the branch's link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

/-- Each header form returns to its own sequence of byte stores. -/
def patternLink (n : Nat) : Word :=
  if n ≤ 75 then 244 else if n ≤ 255 then 202 else 86

/-- The checked branch passes a zero length and exactly the space
required by the independent encoding to the allocation trampoline. -/
theorem patternReserve (mapped : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding m)
    (ex : TextAccess p btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (safe : DisjointRead sp 112 btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (write : Span p.writable sp 112) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (len : r 11 = word bytes.length) (limit : bytes.length ≤ 520) :
    CheckedArrives p ⟨btcdRV64PushEncodingBase + patternSite bytes.length, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧
      t.regs 1 = btcdRV64PushEncodingBase + patternLink bytes.length ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = btcdRV64ByteTypeBase ∧ t.regs 11 = 0 ∧
      t.regs 12 = word (Script.pushEncoding bytes).length ∧
      t.mem = storeLE 8 m (sp + 56) (word (Script.pushEncoding bytes).length)) := by
  simp only [patternSite, patternLink, Spend.signaturePush_length limit]
  split_ifs <;> rv_block mapped
  all_goals
    simp only [stack, len, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro saved
    rv_block saved
    rw [Nat.add_comm _ bytes.length, word, word, BitVec.ofNat_add]
    exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
